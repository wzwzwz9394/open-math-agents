import OMAStatements.S_salem_s_construction_with_exponent_1_from_a_unit_pisot_polyn_p_0125

-- Problem: Salem's construction with exponent 1 from a unit Pisot polynomial
-- Credit: @ArcaneSgtPepper
--
-- A necessary condition for a counterexample in every degree.
-- Write m = P(0)P'(0) - [X^(deg P-1)]P. We prove 2 ≤ m ≤ 6 and
-- give a separate interval for the Pisot root for each of these five
-- integers. The main new step excludes the boundary cases m = 1, 7.
--
-- We construct integral moments from P*/(P*+P(0)XP). Filtering the
-- form along a null direction gives a positive Toeplitz kernel. With
-- only its first off-diagonal fixed, the search must deal with long
-- prefixes of unbounded length. It closes those prefixes by testing
-- a reflected pair of blocks at the first departure from a periodic
-- pattern. The final interval tests use one more vector, obtained by
-- evaluating at the reciprocal of the Pisot root. Each cut is checked
-- on the entire trace interval by integer arithmetic in the kernel.
--
-- We also prove σ > 1+5/10^16 with no degree restriction. Remove the
-- reciprocal pair from b. The remaining kernel has diagonal at most
-- four. For a suitable complex polynomial of degree 28, summing its
-- values on a normalized block against a Fourier matrix of order N
-- gives at most 8167953284052 N^(3/2) by Cauchy-Schwarz. If σ were
-- smaller, rounding powers in two directions would give at least
-- 950000 N^2 for N=9000000^2. The polynomial estimates are certified
-- on 33 arcs by integer arithmetic. The large matrix stays symbolic.
--
-- Finally we change the input polynomial if m = 2. The new
-- reciprocal polynomial is (2-X^2)P*-(1-X-X^2)P(0)P. We show
-- that it has one simple root in the disk by tracking the negative
-- index of a modified kernel, then remove the possible factors at
-- +1 and -1. The new Pisot number is larger, has a different m,
-- and gives the very same root σ. It suffices to handle m = 3,4,5,6.
--
-- Background and question: T. A. Salem, doi:10.5281/zenodo.25514173.
-- See also T. A. Salem, doi:10.5281/zenodo.24662277 for the qualitative gap.
-- The four remaining hypotheses are restrictions of the question.

open Polynomial
open OMA.S_salem_s_construction_with_exponent_1_from_a_unit_pisot_polyn_p_0125
namespace OMA.R_salem_s_construction_with_exponent_1_from_a_unit_pisot_polyn_p_0125_R1
noncomputable section


def H1 : Prop :=
  ∀ θ : ℝ, IsPisot θ → ((minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1) →
    let m := (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff
    (m = 3 ∧ 2204 ≤ 1000*θ ∧ 1000*θ < 3033) →
    ∀ σ : ℝ, 1+1/2000000000000000 < σ →
      aeval σ (X * minpoly ℤ θ + C ((minpoly ℤ θ).coeff 0) * (minpoly ℤ θ).reverse) = 0 →
        ∀ ρ : ℝ, aeval ρ lehmer = 0 → ρ ≤ σ

def H2 : Prop :=
  ∀ θ : ℝ, IsPisot θ → ((minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1) →
    let m := (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff
    (m = 4 ∧ 2584 ≤ 1000*θ ∧ 1000*θ < 3325) →
    ∀ σ : ℝ, 1+1/2000000000000000 < σ →
      aeval σ (X * minpoly ℤ θ + C ((minpoly ℤ θ).coeff 0) * (minpoly ℤ θ).reverse) = 0 →
        ∀ ρ : ℝ, aeval ρ lehmer = 0 → ρ ≤ σ

def H3 : Prop :=
  ∀ θ : ℝ, IsPisot θ → ((minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1) →
    let m := (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff
    (m = 5 ∧ 3014 ≤ 1000*θ ∧ 1000*θ < 3583) →
    ∀ σ : ℝ, 1+1/2000000000000000 < σ →
      aeval σ (X * minpoly ℤ θ + C ((minpoly ℤ θ).coeff 0) * (minpoly ℤ θ).reverse) = 0 →
        ∀ ρ : ℝ, aeval ρ lehmer = 0 → ρ ≤ σ

def H4 : Prop :=
  ∀ θ : ℝ, IsPisot θ → ((minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1) →
    let m := (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff
    (m = 6 ∧ 3438 ≤ 1000*θ ∧ 1000*θ < 3808) →
    ∀ σ : ℝ, 1+1/2000000000000000 < σ →
      aeval σ (X * minpoly ℤ θ + C ((minpoly ℤ θ).coeff 0) * (minpoly ℤ θ).reverse) = 0 →
        ∀ ρ : ℝ, aeval ρ lehmer = 0 → ρ ≤ σ

-- The difference of two squares and the exceptional root

open scoped ComplexConjugate

lemma rev_linear_factor (a : ℂ) :
    ((X - C a).reverse.map (starRingEnd ℂ)) = 1 - C (conj a)*X := by
  rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C]
  simp

lemma kernel_step (a : ℂ) (A B : ℂ[X]) (S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)))
    (hs : ∀ L p, S L p = L (X*p))
    (G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ))
    (hG : ∀ L M, G L M - G (S L) (S M) =
      L B * conj (M B) - L A * conj (M A)) :
    ∃ K : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ),
      (∀ L M, K L M - K (S L) (S M) =
        L ((1-C (conj a)*X)*B) * conj (M ((1-C (conj a)*X)*B)) -
        L ((X-C a)*A) * conj (M ((X-C a)*A))) ∧
      (∀ L M, K L M = G (S L - a • L) (S M - a • M) +
        (1-a*conj a) * L B * conj (M B)) := by
  let T := S - a • (LinearMap.id : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)))
  let K : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ) :=
    LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
      (fun L M => G (T L) (T M) + (1-a*conj a) * L B * conj (M B))
      (by intros; simp only [map_add, LinearMap.add_apply]; ring)
      (by intros; simp only [map_smul, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
      (by intros; simp only [map_add, LinearMap.add_apply]; ring)
      (by intros; simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul]; ring)
  refine ⟨K, ?_, fun L M => rfl⟩
  intro L M
  have e (P : ℂ[X]) (L : (ℂ[X] →ₗ[ℂ] ℂ)) : T L P = L ((X-C a)*P) := by
    change (S L - a • L) P = _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hs, sub_mul, map_sub, ← smul_eq_C_mul, map_smul]
  have g (L : (ℂ[X] →ₗ[ℂ] ℂ)) : S (T L) = T (S L) := by
    change S (S L - a • L) = S (S L) - a • S L
    rw [map_sub, map_smul]
  have t (L : (ℂ[X] →ₗ[ℂ] ℂ)) : L ((1-C (conj a)*X)*B) = L B - conj a * S L B := by
    rw [hs, sub_mul, one_mul, mul_assoc, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have gg := hG (T L) (T M)
  rw [g, g, e A, e A, show T L B = S L B - a * L B from rfl,
    show T M B = S M B - a * M B from rfl] at gg
  rw [t, t]
  change G (T L) (T M) + (1-a*conj a)*L B * conj (M B) -
    (G (T (S L)) (T (S M)) + (1-a*conj a)*S L B * conj (S M B)) = _
  simp only [map_sub, map_mul, starRingEnd_self_apply] at gg ⊢
  linear_combination gg

lemma stable_kernel (l : Multiset ℂ) (hl : ∀ a ∈ l, ‖a‖ < 1) (S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)))
    (hs : ∀ L p, S L p = L (X*p)) :
    let A := (l.map fun x => X - C x).prod
    let B := A.reverse.map (starRingEnd ℂ)
    ∃ G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ), (∀ L, 0 ≤ (G L L).re) ∧
      (∀ L M, G L M = conj (G M L)) ∧
      (∀ L M, G L M - G (S L) (S M) = L B * conj (M B) - L A * conj (M A)) := by
  induction l using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_, ?_⟩ <;> simp [reverse]
  | @cons a l ih =>
    have ha := hl a (Multiset.mem_cons_self _ _)
    obtain ⟨G, gp, gs, gt⟩ := ih (fun a h => hl a (Multiset.mem_cons_of_mem h))
    obtain ⟨K, kt, ke⟩ := kernel_step a _ _ S hs G gt
    refine ⟨K, ?_, ?_, ?_⟩
    · intro L
      rw [ke, mul_assoc, Complex.mul_conj, Complex.mul_conj]
      have p := gp (S L - a • L)
      have h : Complex.normSq a ≤ 1 := by
        rw [← Complex.sq_norm]
        nlinarith [norm_nonneg a]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re,
        Complex.one_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact add_nonneg p (mul_nonneg (sub_nonneg.mpr h) (Complex.normSq_nonneg _))
    · intro L M
      rw [ke, ke, gs]
      simp only [map_add, map_mul, map_sub, map_one, starRingEnd_self_apply]
      ring
    · simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain,
        Polynomial.map_mul, rev_linear_factor]
      exact kt

lemma evalCM (p : ℤ[X]) (x : ℝ) :
    eval (x : ℂ) (p.map (algebraMap ℤ ℂ)) = (aeval x p : ℝ) := by
  rw [eval_map, ← aeval_def]
  exact aeval_algebraMap_apply ℂ x p

lemma lift_fac {θ : ℝ} (h : IsPisot θ) :
    let p := minpoly ℤ θ
    ∃ l : Multiset ℂ, (∀ a ∈ l, ‖a‖ < 1) ∧
      p.map (algebraMap ℤ ℂ) = (X-C (θ:ℂ)) * (l.map fun x => X-C x).prod := by
  classical
  let p := minpoly ℤ θ
  let P := p.map (algebraMap ℤ ℂ)
  have hp : p.Monic := minpoly.monic h.1
  have hP : P.Monic := hp.map _
  have hir : Irreducible (p.map (algebraMap ℤ ℚ)) :=
    (hp.irreducible_iff_irreducible_map_fraction_map).mp (minpoly.irreducible h.1)
  have sep : P.Separable := by
    have := hir.separable.map (f := algebraMap ℚ ℂ)
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
    exact this
  have nd := nodup_roots sep
  have rt : (θ:ℂ) ∈ P.roots := by
    rw [mem_roots hP.ne_zero, IsRoot.def]
    change eval _ (p.map _) = _
    rw [evalCM, show aeval θ p = 0 from minpoly.aeval _ _, Complex.ofReal_zero]
  refine ⟨P.roots.erase θ, ?_, ?_⟩
  · intro a ha
    apply h.2.2 a
    · have r := (mem_roots hP.ne_zero).mp (Multiset.mem_of_mem_erase ha)
      rw [IsRoot.def] at r
      rw [aeval_def, ← eval_map]
      exact r
    · rintro rfl
      exact nd.notMem_erase ha
  · have e := (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
    conv_rhs at e => rw [← Multiset.cons_erase rt, Multiset.map_cons, Multiset.prod_cons]
    exact e

lemma fac_ab (p : ℤ[X]) (hp : p.Monic) :
    let A := (X*p).map (algebraMap ℤ ℂ)
    (A.reverse.map (starRingEnd ℂ)) = p.reverse.map (algebraMap ℤ ℂ) := by
  dsimp only
  rw [Polynomial.map_mul, Polynomial.map_X, reverse_X_mul]
  have e : (p.map (algebraMap ℤ ℂ)).reverse = p.reverse.map (algebraMap ℤ ℂ) := by
    rw [reverse, hp.natDegree_map, reflect_map, reverse]
  rw [e, Polynomial.map_map]
  congr 1
  ext z
  simp

lemma kernel_red {θ : ℝ} (hp : IsPisot θ) (S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)))
    (hs : ∀ L p, S L p = L (X*p)) :
    let P := minpoly ℤ θ
    let A := (X*P).map (algebraMap ℤ ℂ)
    let B := P.reverse.map (algebraMap ℤ ℂ)
    ∃ G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ),
      (∀ L M, G L M = conj (G M L)) ∧
      (∀ L M, G L M - G (S L) (S M) = L B * conj (M B) - L A * conj (M A)) ∧
      (∀ z : ℂ, let E := leval z; G E E = 0 → E B ≠ 0 → (∀ L, G L E = 0 → 0 ≤ (G L L).re)) := by
  classical
  obtain ⟨l, hl, pe⟩ := lift_fac hp
  let R := ((0:ℂ) ::ₘ l).map (fun x => X-C x) |>.prod
  let T := R.reverse.map (starRingEnd ℂ)
  have hr : ∀ a ∈ ((0:ℂ) ::ₘ l), ‖a‖ < 1 := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with h|h
    · simp [h]
    exact hl a h
  obtain ⟨g, gp, gs, gt⟩ := stable_kernel _ hr S hs
  obtain ⟨G, gt', ge⟩ := kernel_step θ R T S hs g gt
  have ar : (X * minpoly ℤ θ).map (algebraMap ℤ ℂ) = (X-C (θ:ℂ))*R := by
    rw [Polynomial.map_mul, Polynomial.map_X, pe]
    simp [R]
    ring
  have br : (minpoly ℤ θ).reverse.map (algebraMap ℤ ℂ) = (1-C (conj (θ:ℂ))*X)*T := by
    rw [← fac_ab _ (minpoly.monic hp.1), ar, reverse_mul_of_domain,
      Polynomial.map_mul, rev_linear_factor]
  have sy : ∀ L M, G L M = conj (G M L) := by
    intro L M
    rw [ge, ge, gs]
    simp only [map_add, map_mul, map_sub, map_one, starRingEnd_self_apply]
    ring
  refine ⟨G, sy, ?_, ?_⟩
  · rw [ar, br]
    exact gt'
  · intro z E hE hB L hL
    have hv : E T ≠ 0 := by
      rw [br] at hB
      intro v
      apply hB
      change eval z T = 0 at v
      rw [show E = leval z from rfl, leval_apply, eval_mul, v, mul_zero]
    let c := L T / E T
    let U := L - c • E
    have h : U T = 0 := by
      change L T - c * E T = 0
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
    have hel : G E L = 0 := by rw [sy, hL, map_zero]
    have eq : G U U = G L L := by
      dsimp [U]
      simp only [map_sub, LinearMap.sub_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, hL, hel, hE, mul_zero, sub_zero]
    rw [← eq, ge, h, mul_zero, zero_mul, add_zero]
    exact gp _

lemma divX_map_ZC (p : ℤ[X]) :
    (p.map (algebraMap ℤ ℂ)).divX = p.divX.map (algebraMap ℤ ℂ) := by
  ext i
  simp only [coeff_divX, coeff_map]

lemma take_tail {q : ℂ[X]} (hq : q.coeff 0 = 1) :
    ∃ L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ), L 0 = lcoeff ℂ 0 ∧
      (∀ i p, L (i+1) p = L i (p.divX - p.coeff 0 • q.divX)) ∧
      (∀ i p, L (i+1) (X*p) = L i p) ∧
      (∀ i, L (i+1) q = 0) := by
  let T : ℂ[X] →ₗ[ℂ] ℂ[X] :=
    { toFun := fun p => p.divX - p.coeff 0 • q.divX
      map_add' := by
        intro p r
        simp only [divX_add, coeff_add, add_smul]
        abel
      map_smul' := by
        intro z p
        change (z • p).divX - (z • p).coeff 0 • q.divX =
          z • (p.divX - p.coeff 0 • q.divX)
        rw [smul_sub, coeff_smul, smul_eq_mul, mul_smul]
        exact congrArg (fun w : ℂ[X] => w - z • p.coeff 0 • q.divX)
          (show (z • p).divX = z • p.divX by rw [smul_eq_C_mul, divX_C_mul, smul_eq_C_mul]) }
  let L := Nat.rec (motive := fun _ => (ℂ[X] →ₗ[ℂ] ℂ))
    (lcoeff ℂ 0) (fun _ M => M.comp T)
  refine ⟨L, rfl, fun i p => rfl, ?_, ?_⟩
  · intro i p
    change L i ((X*p).divX - (X*p).coeff 0 • q.divX) = _
    rw [coeff_X_mul_zero, zero_smul, sub_zero]
    congr 1
    ext j
    rw [coeff_divX, coeff_X_mul]
  · intro i
    change L i (q.divX - q.coeff 0 • q.divX) = _
    rw [hq, one_smul, sub_self, map_zero]

lemma take_tail_int {q : ℤ[X]} {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)}
    (hz : L 0 = lcoeff ℂ 0)
    (he : ∀ i p, L (i+1) p = L i (p.divX - p.coeff 0 • (q.map (algebraMap ℤ ℂ)).divX))
    (p : ℤ[X]) (n : ℕ) : ∃ a : ℤ, L n (p.map (algebraMap ℤ ℂ)) = a := by
  induction n generalizing p with
  | zero => exact ⟨p.coeff 0, by rw [hz, lcoeff_apply, coeff_map]; rfl⟩
  | succ n ih =>
    rw [he, divX_map_ZC, divX_map_ZC, coeff_map, smul_eq_C_mul]
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C] using
      ih (p.divX - C (p.coeff 0) * q.divX)

lemma take_tail_injective {q : ℂ[X]} {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)}
    (hz : L 0 = lcoeff ℂ 0)
    (he : ∀ i p, L (i+1) p = L i (p.divX - p.coeff 0 • q.divX))
    (p : ℂ[X]) (h : ∀ n, L n p = 0) : p = 0 := by
  ext i
  rw [coeff_zero]
  induction i generalizing p with
  | zero => simpa only [hz, lcoeff_apply] using h 0
  | succ i ih =>
    have h0 : p.coeff 0 = 0 := by simpa only [hz, lcoeff_apply] using h 0
    rw [← coeff_divX]
    apply ih
    intro n
    simpa only [he n, h0, zero_smul, sub_zero] using h (n+1)

lemma take_tail_root {q : ℂ[X]} {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)}
    (hz : L 0 = lcoeff ℂ 0)
    (he : ∀ i p, L (i+1) p = L i (p.divX - p.coeff 0 • q.divX))
    (hq : q.coeff 0 = 1) {r : ℂ} (hr : eval r q = 0)
    (p : ℂ[X]) (k : ℕ) (h : ∀ n, k ≤ n → L n p = 0) : eval r p = 0 := by
  induction k generalizing p with
  | zero => rw [take_tail_injective hz he p (fun n => h n (Nat.zero_le n)), eval_zero]
  | succ k ih =>
    have hh := ih (p.divX - p.coeff 0 • q.divX)
      (fun n hn => by rw [← he]; exact h _ (Nat.succ_le_succ hn))
    have e : p = X * (p.divX - p.coeff 0 • q.divX) + C (p.coeff 0)*q := by
      rw [smul_eq_C_mul, mul_sub]
      have eq := X_mul_divX_add q
      rw [hq, map_one] at eq
      linear_combination -(X_mul_divX_add p) + C (p.coeff 0) * eq
    rw [e, eval_add, eval_mul, eval_mul, hh, hr, mul_zero, mul_zero, zero_add]

lemma take_tail_power {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} (hx : ∀ i p, L (i+1) (X*p) = L i p)
    (p : ℂ[X]) (n k : ℕ) : L (n+k) (X^k*p) = L n p := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, pow_succ', mul_assoc, hx, ih]

-- The Gram matrix of the Taylor coefficients

section
variable {S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))} {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)}
  {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {A B : ℂ[X]} {f : ℕ → ℤ}
  (hs : ∀ M p, S M p = M (X*p))
  (gt : ∀ M N, G M N - G (S M) (S N) = M B * conj (N B) - M A * conj (N A))
  (gz : S (L 0) = 0) (gh : ∀ i, S (L (i+1)) = L i)
  (lf : ∀ i, L i B = f i)
  (la : ∀ i, L i A = (if i = 0 then 1 else 0) - (f i : ℂ))
  (gf : f 0 = 1)

include gt gz gh lf la gf in
lemma gram_eq (i j : ℕ) : G (L i) (L j) = (f (i-j+(j-i)) : ℂ) := by
  induction i generalizing j with
  | zero =>
    have h := gt (L 0) (L j)
    rw [gz, map_zero, LinearMap.zero_apply] at h
    simpa [la, lf, gf] using h
  | succ i ih =>
    have h := gt (L (i+1)) (L j)
    cases j with
    | zero =>
      rw [gz, map_zero] at h
      simpa [la, lf, gf] using h
    | succ j =>
      rw [gh, gh, ih, lf, lf, la, la] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, map_neg, neg_mul_neg, sub_self] at h
      rw [Nat.add_sub_add_right, Nat.add_sub_add_right]
      exact sub_eq_zero.mp h

include hs in
lemma eval_shift (z : ℂ) : S (leval z) = z • leval z := by
  apply LinearMap.ext
  intro p
  rw [hs, leval_apply, eval_mul, eval_X, LinearMap.smul_apply, leval_apply, smul_eq_mul]

include gt hs in
lemma gram_eval (x : ℝ) :
    (1 - (x:ℂ)^2)*G (leval x) (leval x) =
      (eval (x:ℂ) B)*conj (eval (x:ℂ) B) - (eval (x:ℂ) A)*conj (eval (x:ℂ) A) := by
  have h := gt (leval x) (leval x)
  rw [eval_shift hs, G.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, Complex.conj_ofReal,
    smul_eq_mul, smul_eq_mul] at h
  rw [show (1 - (x:ℂ)^2)*G (leval x) (leval x) =
    G (leval x) (leval x) - (x:ℂ)*((x:ℂ)*G (leval x) (leval x)) by ring]
  exact h

include gt hs gh lf la in
lemma gram_row (x : ℝ) (i : ℕ) :
    G (L (i+1)) (leval x) - (x:ℂ)*G (L i) (leval x) =
      (f (i+1) : ℂ) * conj (eval (x:ℂ) (B+A)) := by
  have h := gt (L (i+1)) (leval x)
  rw [gh, eval_shift hs, map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, lf, la] at h
  rw [h, eval_add, map_add]
  simp only [leval_apply, Nat.succ_ne_zero, ↓reduceIte]
  ring

include gt gz lf la gf in
lemma gram_row_zero (z : ℂ) : G (L 0) (leval z) = conj (eval z B) := by
  have h := gt (L 0) (leval z)
  rw [gz, map_zero, LinearMap.zero_apply] at h
  simpa [la, lf, gf, leval_apply] using h

end

section
variable {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)} {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {f b : ℕ → ℤ} {r s : ℝ}
  (gr : ∀ i j, G (L i) (L j) = (f (i-j+(j-i)) : ℂ))
  (ge : ∀ M N, G M N = conj (G N M))
  (gf : f 0 = 1)
  (b0 : b 0 = 4)
  (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
  (f1 : f 1 = -1) (ss : 1+r*r=r*s)

include gr gf b0 bf f1 ss in
lemma filtered_eq (m n : ℕ) :
    G (L (m+1) - (r:ℂ) • L m) (L (n+1) - (r:ℂ) • L n) =
      (r:ℂ) * (b (m-n+(n-m)) + ((s:ℂ)-2)*f (m-n+(n-m))) := by
  simp only [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply,
     LinearMap.map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, gr]
  have es : (1:ℂ) + r*r = r*s := by exact_mod_cast ss
  rcases lt_trichotomy m n with mn|mn|mn
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt mn
    rw [show m+1-(m+i+1+1)+(m+i+1+1-(m+1))=i+1 by omega,
        show m+1-(m+i+1)+(m+i+1-(m+1))=i by omega,
        show m-(m+i+1+1)+(m+i+1+1-m)=i+2 by omega,
        show m-(m+i+1)+(m+i+1-m)=i+1 by omega, bf]
    push_cast
    linear_combination (f (i+1):ℂ)*es
  · subst n
    simp only [Nat.sub_self, zero_add,
      show m+1-m+(m-(m+1))=1 by omega, show m-(m+1)+(m+1-m)=1 by omega, gf, b0, f1]
    push_cast
    linear_combination es
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt mn
    rw [show n+i+1+1-(n+1)+(n+1-(n+i+1+1))=i+1 by omega,
        show n+i+1+1-n+(n-(n+i+1+1))=i+2 by omega,
        show n+i+1-(n+1)+(n+1-(n+i+1))=i by omega,
        show n+i+1-n+(n-(n+i+1))=i+1 by omega, bf]
    push_cast
    linear_combination (f (i+1):ℂ)*es

include ge in
lemma pos_real (E Z : (ℂ[X] →ₗ[ℂ] ℂ)) (hz : G Z E ≠ 0)
    (hp : ∀ M, G M E = 0 → 0 ≤ (G M M).re) (hr : 0 < r) :
    ∃ K : (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] ℝ,
      (∀ x, 0 ≤ K x x) ∧ (∀ x y, K x y = K y x) ∧
      (∀ x y, G x E = 0 → G y E = 0 → r * K x y = (G x y).re) := by
  let T : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)) :=
    { toFun := fun x => x - (G x E/G Z E) • Z
      map_add' := by
        intro x y
        simp only [map_add, LinearMap.add_apply, add_div, add_smul]
        abel
      map_smul' := by
        intro c x
        change c • x - (G (c • x) E / G Z E) • Z = c • (x - (G x E/G Z E) • Z)
        rw [G.map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub] }
  have ort (x : (ℂ[X] →ₗ[ℂ] ℂ)) : G (T x) E = 0 := by
    change G (x - (G x E/G Z E) • Z) E = 0
    rw [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply, smul_eq_mul,
         div_mul_cancel₀ _ hz, sub_self]
  let K : (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => (G (T x) (T y)).re/r)
      (by intros; simp [add_div])
      (by
        intro c x y
        rw [← Complex.coe_smul, T.map_smul, G.map_smul, LinearMap.smul_apply, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          smul_eq_mul, mul_div_assoc])
      (by intros; simp [add_div])
      (by
        intro c x y
        rw [← Complex.coe_smul, T.map_smul, LinearMap.map_smulₛₗ, Complex.conj_ofReal,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          smul_eq_mul, mul_div_assoc])
  refine ⟨K, fun x => div_nonneg (hp (T x) (ort x)) hr.le, ?_, ?_⟩
  · intro x y
    change (G (T x) (T y)).re/r = (G (T y) (T x)).re/r
    rw [ge, Complex.conj_re]
  · intro x y hx hy
    have fx : T x = x := by change x - (G x E/G Z E) • Z = x; rw [hx, zero_div, zero_smul, sub_zero]
    have fy : T y = y := by change y - (G y E/G Z E) • Z = y; rw [hy, zero_div, zero_smul, sub_zero]
    change r * ((G (T x) (T y)).re/r) = _
    rw [fx, fy, mul_div_cancel₀ _ hr.ne']

end

section
variable {S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))} {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)}
  {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {A B : ℂ[X]} {f : ℕ → ℤ}
  (hs : ∀ M p, S M p = M (X*p))
  (gt : ∀ M N, G M N - G (S M) (S N) = M B * conj (N B) - M A * conj (N A))
  (gz : S (L 0) = 0) (gh : ∀ i, S (L (i+1)) = L i)
  (lf : ∀ i, L i B = f i)
  (la : ∀ i, L i A = (if i = 0 then 1 else 0) - (f i : ℂ))
  (gf : f 0 = 1)

include gt in
lemma gram_eval_pair (x y : ℝ) (M N : (ℂ[X] →ₗ[ℂ] ℂ))
    (hm : S M = (x:ℂ) • M) (hn : S N = (y:ℂ) • N) :
    (1-(x:ℂ)*y)*G M N = M B*conj (N B)-M A*conj (N A) := by
  have h := gt M N
  rw [hm, hn, G.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ,
     Complex.conj_ofReal, smul_eq_mul, smul_eq_mul] at h
  rw [← h]
  ring

include hs gt gz gh lf la gf in
lemma at_small_zero {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hq : eval (r:ℂ) (B+A) = 0) :
    let E := leval (r:ℂ)
    G E E = 0 ∧
      (∀ i, G (L (i+1) - (r:ℂ) • L i) E = 0) ∧
      G (L 0) E = conj (E B) := by
  dsimp only
  refine ⟨?_, ?_, gram_row_zero gt gz lf la gf r⟩
  · have h := gram_eval hs gt r
    rw [eval_add] at hq
    rw [eq_neg_of_add_eq_zero_left hq, map_neg, neg_mul_neg, sub_self] at h
    have h1 : (1:ℂ)-(r:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (1:ℝ)-r^2 ≠ 0 by nlinarith)
    exact (mul_eq_zero.mp h).resolve_left h1
  · intro i
    rw [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply, smul_eq_mul,
      gram_row hs gt gh lf la, hq, map_zero, mul_zero]

include gt gz gh la gf in
lemma at_pisot {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    {M : (ℂ[X] →ₗ[ℂ] ℂ)} (hm : S M = (u:ℂ) • M) (ha : M A = 1) (hb : M B = 0)
    (h1 : f 1 = -1) :
    G M M = -1/(1-(u:ℂ)^2) ∧ G (L 0) M = 0 ∧
    G (L 1) M = -1 ∧ G (L 2) M = (f 2:ℂ) - u := by
  have h0 := gt (L 0) M
  rw [gz, map_zero, LinearMap.zero_apply, hb, ha, map_zero, map_one, la, gf] at h0
  have s0 : G (L 0) M = 0 := by simpa using h0
  have eq (i : ℕ) : G (L (i+1)) M = (u:ℂ)*G (L i) M + (f (i+1):ℂ) := by
    have h := gt (L (i+1)) M
    rw [gh, hm, LinearMap.map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul,
      hb, ha, map_zero, map_one, la, if_neg (Nat.succ_ne_zero i)] at h
    linear_combination h
  have s1 : G (L 1) M = -1 := by simpa [h1, s0] using eq 0
  refine ⟨?_, s0, s1, ?_⟩
  · have h := gt M M
    rw [hm, G.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, Complex.conj_ofReal,
      smul_eq_mul, smul_eq_mul, ha, hb, map_zero, map_one] at h
    have u0 : (1:ℂ)-(u:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (1:ℝ)-u^2 ≠ 0 by nlinarith)
    apply (eq_div_iff u0).mpr
    linear_combination h
  · have h := eq 1
    rw [s1] at h
    linear_combination h

end

section
variable {S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))} {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)}
  {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {A B : ℂ[X]} {f : ℕ → ℤ}
  (hs : ∀ M p, S M p = M (X*p))
  (gt : ∀ M N, G M N - G (S M) (S N) = M B * conj (N B) - M A * conj (N A))
  (gz : S (L 0) = 0) (gh : ∀ i, S (L (i+1)) = L i)
  (lf : ∀ i, L i B = f i)
  (la : ∀ i, L i A = (if i = 0 then 1 else 0) - (f i : ℂ))
  (gf : f 0 = 1)


include hs gt gz gh lf la gf in
lemma root_vector {r u x s : ℝ} (hu : 0 < u) (hu' : u < 1)
    (ux : x * u = 1) (ss : 1+r*r=r*s)
    (h1 : f 1 = -1) (sym : ∀ M N, G M N = conj (G N M))
    (hq : eval (r:ℂ) (B+A) = 0)
    (hA : eval (u:ℂ) A ≠ 0) (hB : eval (u:ℂ) B = 0) :
    ∃ V : (ℂ[X] →ₗ[ℂ] ℂ), G V (leval r) = 0 ∧
      G V V = (r:ℂ)*(2*x-s)/(1-(u:ℂ)^2) ∧
      G (L 1 - (r:ℂ) • L 0) V = (r:ℂ)*(x+1) ∧
      G (L 2 - (r:ℂ) • L 1) V = (r:ℂ)*(-(f 2:ℂ) - s + u) ∧
      (∀ i, G (L (i+2) - (r:ℂ) • L (i+1)) V - (u:ℂ)*G (L (i+1) - (r:ℂ) • L i) V =
        (r:ℂ)*((s:ℂ)*f (i+1)-f i-f (i+2))) := by
  let M := (eval (u:ℂ) A)⁻¹ • leval (u:ℂ)
  have ha : M A = 1 := inv_mul_cancel₀ hA
  have hb : M B = 0 := by
    change (eval (u:ℂ) A)⁻¹ * eval (u:ℂ) B = 0
    rw [hB, mul_zero]
  have hm : S M = (u:ℂ) • M := by
    rw [show M = (eval (u:ℂ) A)⁻¹ • leval (u:ℂ) from rfl, map_smul, eval_shift hs, smul_comm]
  obtain ⟨mm, z0, z1, z2⟩ := at_pisot gt gz gh la gf hu hu' hm ha hb h1
  have g0 := gram_eq gt gz gh lf la gf 0 0
  have g1 := gram_eq gt gz gh lf la gf 1 0
  have g2 := gram_eq gt gz gh lf la gf 2 0
  norm_num [gf,h1] at g0 g1 g2
  have m0 : G M (L 0) = 0 := by rw [sym,z0,map_zero]
  have ec : (x:ℂ)*u=1 := by exact_mod_cast ux
  have er : (1:ℂ)+r*r=r*s := by exact_mod_cast ss
  refine ⟨((x:ℂ)-r) • M - (x:ℂ) • L 0, ?_, ?_, ?_, ?_, ?_⟩
  · have t := gram_eval_pair gt u r M (leval r) hm (eval_shift hs _)
    have q : leval (r:ℂ) A = -leval (r:ℂ) B := by
      rw [eval_add] at hq
      exact eq_neg_of_add_eq_zero_right hq
    rw [ha, hb, zero_mul, zero_sub, one_mul, q, map_neg, neg_neg] at t
    rw [map_sub, LinearMap.sub_apply, G.map_smul, G.map_smul (x:ℂ) (L 0), LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, gram_row_zero gt gz lf la gf]
    rw [leval_apply] at t
    linear_combination (x:ℂ)*t + r * G M (leval r) * ec
  · simp only [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, smul_eq_mul, Complex.conj_ofReal, mm, m0, z0, g0]
    have up : (1:ℂ) - (u:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1:ℝ)-u^2 ≠ 0 by nlinarith)
    field_simp
    linear_combination -((x:ℂ)*u+1)*ec - er
  · simp only [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, smul_eq_mul, Complex.conj_ofReal, z1,z0,g1,g0]
    ring
  · simp only [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, smul_eq_mul, Complex.conj_ofReal, z2,z1,g2,g1]
    linear_combination -ec - er
  · intro i
    have g (j : ℕ) : G (L j) (L 0) = (f j:ℂ) := by simpa using gram_eq gt gz gh lf la gf j 0
    have eq (j : ℕ) : G (L (j+1)) M = (u:ℂ)*G (L j) M + (f (j+1):ℂ) := by
      have h := gt (L (j+1)) M
      rw [gh, hm, (G (L j)).map_smulₛₗ (u:ℂ) M, Complex.conj_ofReal, smul_eq_mul,
        hb, ha, map_zero, map_one, la, if_neg (Nat.succ_ne_zero j)] at h
      linear_combination h
    simp only [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, smul_eq_mul, Complex.conj_ofReal, g]
    linear_combination ((x:ℂ)-r)*eq (i+1)-((x:ℂ)-r)*r*eq i +
        ((f (i+1):ℂ)-r*f i)*ec + (f (i+1):ℂ)*er
end

lemma stable_product (l : Multiset ℂ) (hl : ∀ t ∈ l, ‖t‖ < 1) :
    ‖eval 0 ((l.map fun a => X - C a).prod)‖ ≤ 1 ∧
    (‖eval 0 ((l.map fun a => X - C a).prod)‖ = 1 → l = 0) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a l ih =>
    have ha := hl a (Multiset.mem_cons_self _ _)
    have h := (ih (fun _ h => hl _ (Multiset.mem_cons_of_mem h))).1
    have eq : ‖eval 0 (((a ::ₘ l).map fun t => X-C t).prod)‖ < 1 := by
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
        zero_sub, norm_mul, norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg a) h).trans_lt ha
    exact ⟨eq.le, fun e => (eq.ne e).elim⟩

lemma stable_member (l : Multiset ℂ) (u : ℂ)
    (h : eval u ((l.map fun t => X-C t).prod) = 0) : u ∈ l := by
  induction l using Multiset.induction_on with
  | empty => simp at h
  | @cons a l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C] at h
    rw [Multiset.mem_cons]
    rcases mul_eq_zero.mp h with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    exact Or.inr (ih e)

lemma reciprocal_pair {θ : ℝ} (ht : IsPisot θ)
    (hu : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hz : aeval θ⁻¹ (minpoly ℤ θ) = 0) :
    let p := minpoly ℤ θ
    p.map (algebraMap ℤ ℂ) = (X-C (θ:ℂ)) * (X-C (↑(θ⁻¹:ℝ):ℂ)) ∧
    p.coeff 0 = 1 ∧ p.reverse = p := by
  classical
  let p := minpoly ℤ θ
  have ht1 := ht.2.1
  have ht0 : 0 < θ := by linarith
  have hi : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
  obtain ⟨l, hl, he⟩ := lift_fac ht
  have hm : (↑(θ⁻¹:ℝ):ℂ) ∈ l := by
    have h : eval (↑(θ⁻¹:ℝ):ℂ) (p.map (algebraMap ℤ ℂ)) = 0 := by rw [evalCM, hz, Complex.ofReal_zero]
    rw [he, eval_mul, eval_sub, eval_X, eval_C] at h
    apply stable_member
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr
      (Complex.ofReal_injective.ne (hi.trans ht1).ne))
  let t := l.erase (↑(θ⁻¹:ℝ):ℂ)
  have hh : p.map (algebraMap ℤ ℂ) = (X-C (θ:ℂ)) * (X-C (↑(θ⁻¹:ℝ):ℂ)) *
      ((t.map fun a => X-C a).prod) := by
    conv_lhs => rw [he, ← Multiset.cons_erase hm, Multiset.map_cons, Multiset.prod_cons]
    rw [mul_assoc]
  have en : eval 0 ((t.map fun a => X-C a).prod) = (p.coeff 0:ℂ) := by
    have h : eval 0 (p.map (algebraMap ℤ ℂ)) = (p.coeff 0:ℂ) := by rw [← coeff_zero_eq_eval_zero, coeff_map];rfl
    rw [hh, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, zero_sub, zero_sub,
      neg_mul_neg, ← Complex.ofReal_mul, mul_inv_cancel₀ ht0.ne', Complex.ofReal_one, one_mul] at h
    exact h
  have hz0 : t = 0 := by
    apply (stable_product t (fun _ h => hl _ (Multiset.mem_of_mem_erase h))).2
    rw [en]
    rcases hu with h|h <;> simp [p,h]
  rw [hz0, Multiset.map_zero, Multiset.prod_zero, mul_one] at hh
  have ec : p.coeff 0 = 1 := by
    rw [hz0, Multiset.map_zero, Multiset.prod_zero, eval_one] at en
    exact_mod_cast en.symm
  refine ⟨hh, ec, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (by exact Int.cast_injective)
  have hp : p.Monic := minpoly.monic ht.1
  rw [show p.reverse.map (algebraMap ℤ ℂ) = (p.map (algebraMap ℤ ℂ)).reverse from
     (by rw [reverse, reverse, hp.natDegree_map, reflect_map]), hh, reverse_mul_of_domain]
  have r (x : ℂ) : (X-C x).reverse = 1-C x*X := by
    rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
  rw [r, r]
  have h1 : (C (θ:ℂ) : ℂ[X]) * C (↑(θ⁻¹:ℝ):ℂ) = 1 := by
    rw [← map_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht0.ne', Complex.ofReal_one, map_one]
  linear_combination (X^2-1)*h1

-- Reciprocity, irrationality of the trace and the strict trace bound

lemma reverse_point {x : ℝ} (hx : x ≠ 0) (p : ℤ[X]) :
    aeval x⁻¹ p.reverse*x^p.natDegree = aeval x p := by
  let := invertibleOfNonzero hx
  simpa only [invOf_eq_inv, aeval_def] using eval₂_reverse_mul_pow (algebraMap ℤ ℝ) x p

lemma two_roots {p : ℤ[X]} (hp : p.Monic) {x : ℝ} (hx : 1 < x)
    (e : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (hz : aeval x (X*p+C (p.coeff 0)*p.reverse) = 0) :
    aeval x⁻¹ (X*p+C (p.coeff 0)*p.reverse) = 0 ∧ IsIntegral ℤ (x+x⁻¹) := by
  have h0 : x ≠ 0 := by linarith
  have he := reverse_point h0 p
  have hf := reverse_point (inv_ne_zero h0) p
  rw [inv_inv, inv_pow] at hf
  have hq : aeval x⁻¹ (X*p+C (p.coeff 0)*p.reverse) = 0 := by
    rw [map_add, map_mul, map_mul, aeval_X, aeval_C] at hz ⊢
    rw [← hf]
    rw [← he] at hz
    rcases e with h|h <;> rw [h] at hz ⊢ <;>
      norm_num at hz ⊢ <;> field_simp <;> rw [one_div] <;> first | exact hz | linear_combination hz | linear_combination -hz
  have hmon : (X*p+C (p.coeff 0)*p.reverse).Monic := by
    apply (monic_X.mul hp).add_of_left
    apply degree_lt_degree
    rw [natDegree_X_mul hp.ne_zero]
    exact (natDegree_C_mul_le _ _).trans_lt (Nat.lt_succ_of_le p.reverse_natDegree_le)
  exact ⟨hq, (show IsIntegral ℤ x from ⟨_,hmon,hz⟩).add ⟨_,hmon,hq⟩⟩

lemma no_rat_trace {s : ℝ} (hs : IsIntegral ℤ s) (hl : 2 < s) (hu : s < 3)
    (a b : ℤ) (h : (a:ℝ)+s*b=0) : b = 0 := by
  by_contra hn
  let q : ℚ := -(a:ℚ)/b
  have eq : algebraMap ℚ ℝ q = s := by
    simp only [q, map_div₀, map_neg, map_intCast]
    rw [div_eq_iff (by exact_mod_cast hn : (b:ℝ) ≠ 0)]
    linarith
  have hi : IsIntegral ℤ q := by
    obtain ⟨p, hp, hz⟩ := hs
    refine ⟨p, hp, ?_⟩
    change aeval s p = 0 at hz
    change aeval q p = 0
    apply (algebraMap ℚ ℝ).injective
    rw [← aeval_algebraMap_apply, eq, hz, map_zero]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hz, ← IsScalarTower.algebraMap_apply] at eq
  change (z:ℝ) = s at eq
  have h1 : 2 < z := by exact_mod_cast (show (2:ℝ)<z by linarith)
  have h2 : z < 3 := by exact_mod_cast (show (z:ℝ)<3 by linarith)
  omega

lemma not_reciprocal {θ σ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ) (hl : 2 < σ+σ⁻¹) (hu : σ+σ⁻¹ < 3)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0) :
    aeval θ⁻¹ (minpoly ℤ θ) ≠ 0 := by
  intro hp
  obtain ⟨eq,ec,er⟩ := reciprocal_pair h e hp
  have hi := (two_roots (minpoly.monic h.1) hs e hz).2
  rw [ec, er, map_one, one_mul, map_add, map_mul, aeval_X, ← add_one_mul] at hz
  have hz1 := (mul_eq_zero.mp hz).resolve_left (by linarith)
  have hσ : σ = θ := by
    by_contra ne
    have := h.2.2 σ (by rw [aeval_def, ← eval_map, evalCM, hz1, Complex.ofReal_zero])
      (Complex.ofReal_injective.ne ne)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < σ)] at this
    linarith
  subst σ
  have f := congrArg (fun p : ℂ[X] => p.coeff 1) eq
  rw [coeff_map, sub_mul, mul_sub, mul_sub, coeff_sub, coeff_sub, coeff_sub, coeff_X_mul,
    coeff_X_mul, coeff_mul_X, ← map_mul, coeff_C_of_ne_zero one_ne_zero, coeff_C_zero, coeff_C_zero, coeff_X_zero] at f
  have r : (((minpoly ℤ θ).coeff 1:ℤ):ℝ)+(θ+θ⁻¹)*1=0 := by
    apply Complex.ofReal_injective
    push_cast
    change (((minpoly ℤ θ).coeff 1):ℂ) = 0 - ↑(θ⁻¹:ℝ) - ((θ:ℂ)-0) at f
    rw [Complex.ofReal_inv] at f
    linear_combination f
  have ne := no_rat_trace hi hl hu ((minpoly ℤ θ).coeff 1) 1 (by simpa using r)
  contradiction

lemma trace_bounds {σ ρ : ℝ} (hs : 1 < σ) (hr : σ < ρ) (hz : aeval ρ lehmer = 0) :
    2 < σ+σ⁻¹ ∧ σ+σ⁻¹ < 2 + 1321/50000 := by
  have ps : 0 < σ := by linarith
  have pr : 0 < ρ := by linarith
  have hl : 2 < σ+σ⁻¹ := by
    rw [← mul_lt_mul_iff_right₀ ps, mul_add, mul_inv_cancel₀ ps.ne']
    nlinarith
  refine ⟨hl, ?_⟩
  have grow : σ+σ⁻¹ < ρ+ρ⁻¹ := by
    have h : 0 < (ρ-σ)*(ρ*σ-1) := mul_pos (by linarith) (by nlinarith)
    field_simp
    linarith
  apply grow.trans
  let x := ρ+ρ⁻¹-2
  have he : x^5+11*x^4+43*x^3+69*x^2+36*x-1=0 := by
    unfold lehmer at hz
    simp only [map_add, map_sub, map_one, map_pow, aeval_X] at hz
    apply (mul_eq_zero.mp (show ρ^5*(x^5+11*x^4+43*x^3+69*x^2+36*x-1)=0 from ?_)).resolve_left (by positivity)
    dsimp [x]
    field_simp
    linear_combination hz
  by_contra! hn
  have hb : (1321:ℝ)/50000 ≤ x := by dsimp [x];linarith
  have h (n : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1321/50000) hb n
  linarith [h 5, h 4, h 3, h 2]

-- Integral moments and the obstruction to eventual periodicity

lemma no_period {B q : ℂ[X]} {f b : ℕ → ℤ} {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {r : ℝ}
    (hz : L 0 = lcoeff ℂ 0)
    (he : ∀ i p, L (i+1) p = L i (p.divX - p.coeff 0 • q.divX))
    (hx : ∀ i p, L (i+1) (X*p) = L i p)
    (hf : ∀ i, L i B = f i)
    (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
    (hq : q.coeff 0 = 1) (hr : 0 < r) (hr' : r < 1)
    (hqz : eval (r:ℂ) q = 0) (hb : eval (r:ℂ) B ≠ 0) :
    (∀ k N : ℕ, 0 < k → (∀ i, N ≤ i → b (i+k) = b i) → False) := by
  let p := B - X*B - X*B + X*(X*B)
  have ep (i : ℕ) : L (i+2) p = -(b (i+1) : ℂ) := by
    dsimp only [p]
    rw [map_add, map_sub, map_sub, hx (i+1), hx (i+1), hx i, hf, hf, hf, bf]
    push_cast
    ring
  intro k N hk periodic
  have tail : ∀ n, N+2+k ≤ n → L n (p-X^k*p) = 0 := by
    intro n hn
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [map_sub, show N+2+k+a=N+a+k+2 by omega, ep, show N+a+k+2=N+a+2+k by omega,
         take_tail_power hx, ep, show N+a+k+1=N+a+1+k by omega, periodic _ (by omega), sub_self]
  have vanish := take_tail_root hz he hq hqz _ _ tail
  rw [eval_sub, eval_mul, eval_pow, eval_X, ← one_sub_mul] at vanish
  have hpow : (1:ℂ)-(r:ℂ)^k ≠ 0 := by
    exact_mod_cast (show (1:ℝ)-r^k ≠ 0 by
      have := pow_lt_one₀ hr.le hr' hk.ne'
      linarith)
  have hv := (mul_eq_zero.mp vanish).resolve_left hpow
  have e : eval (r:ℂ) p = (1-r:ℂ)^2 * eval (r:ℂ) B := by
    dsimp [p]
    simp only [eval_add, eval_sub, eval_mul, eval_X]
    ring
  rw [e] at hv
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast sub_ne_zero.mpr hr'.ne')) hb hv

set_option maxHeartbeats 800000 in
lemma coeff_data {p : ℤ[X]} (hp : p.Monic) (hc : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hqr : aeval r (X*p+C (p.coeff 0)*p.reverse) = 0)
    (hbr : aeval r p.reverse ≠ 0) :
    let A := (X*(C (p.coeff 0)*p)).map (algebraMap ℤ ℂ)
    let B := p.reverse.map (algebraMap ℤ ℂ)
    ∃ (L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)) (f b : ℕ → ℤ), L 0 = lcoeff ℂ 0 ∧
      (∀ i P, L (i+1) (X*P) = L i P) ∧
      (∀ i, L i B = f i) ∧
      (∀ i, L i A = (if i = 0 then 1 else 0) - (f i:ℂ)) ∧
      f 0 = 1 ∧ f 1 = -1 ∧ b 0 = 4 ∧
      (∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2)) ∧
      (∀ k N : ℕ, 0 < k → (∀ i, N ≤ i → b (i+k) = b i) → False) ∧
      eval (r:ℂ) (B+A) = 0 ∧ eval (r:ℂ) B ≠ 0 ∧
      p.coeff 0*p.coeff 1-p.nextCoeff = 1-f 2 ∧
      (p.coeff 0*p.coeff 1-p.nextCoeff = 2 →
       p.coeff 0*p.coeff 2-p.reverse.coeff 2-2*p.nextCoeff = 3-f 3) := by
  let a := X*(C (p.coeff 0)*p)
  let q := p.reverse + a
  let Q := q.map (algebraMap ℤ ℂ)
  let A := a.map (algebraMap ℤ ℂ)
  let B := p.reverse.map (algebraMap ℤ ℂ)
  have qeq : Q = B+A := Polynomial.map_add _
  have b0 : B.coeff 0 = 1 := by
    rw [show B = p.reverse.map (algebraMap ℤ ℂ) from rfl, coeff_map, coeff_zero_reverse, hp.leadingCoeff, map_one]
  have hq : Q.coeff 0 = 1 := by
    rw [qeq, coeff_add, b0, show A = a.map (algebraMap ℤ ℂ) from rfl, coeff_map, coeff_X_mul_zero, map_zero, add_zero]
  have br : eval (r:ℂ) B ≠ 0 := by rw [evalCM];exact_mod_cast hbr
  have qr : eval (r:ℂ) Q = 0 := by
    have e : q = C (p.coeff 0) * (X*p+C (p.coeff 0)*p.reverse) := by
      dsimp only [q,a]
      rcases hc with h|h <;> rw [h] <;> simp
      ring
    change eval (r:ℂ) (q.map (algebraMap ℤ ℂ)) = _
    rw [evalCM, e, map_mul, hqr, mul_zero, Complex.ofReal_zero]
  obtain ⟨L, hz, he, hx, hL⟩ := take_tail hq
  choose f hf using take_tail_int hz he p.reverse
  have lf : ∀ i, L i B = f i := hf
  have g0 : f 0 = 1 := by
    have e := lf 0
    rw [hz, lcoeff_apply, b0] at e
    exact_mod_cast e.symm
  have la (i : ℕ) : L i A = (if i = 0 then 1 else 0) - (f i:ℂ) := by
    have h : L i Q = (if i = 0 then 1 else 0) := by
      cases i with
      | zero => rw [hz, lcoeff_apply, hq, if_pos rfl]
      | succ i => rw [hL, if_neg (Nat.succ_ne_zero _)]
    rw [qeq, map_add, lf] at h
    linear_combination h
  have g1 : f 1 = -1 := by
    have e := la 1
    dsimp only [A,a] at e
    rw [Polynomial.map_mul, Polynomial.map_X, hx 0, hz, lcoeff_apply, coeff_map, coeff_C_mul] at e
    rcases hc with h|h <;> rw [h] at e <;> norm_num at e <;>
      exact_mod_cast (show (f 1 : ℂ) = -1 by linear_combination e)
  have char2 : p.coeff 0*p.coeff 1-p.nextCoeff = 1-f 2 := by
    have ee : ((p.coeff 0:ℂ)*(p.coeff 0:ℂ)) = 1 := by rcases hc with h|h <;> norm_num [h]
    have t := la 2
    dsimp only [A,a] at t
    rw [Polynomial.map_mul, Polynomial.map_X, hx 1, he 0, hz,lcoeff_apply,coeff_sub,coeff_smul,
      smul_eq_mul,coeff_divX,coeff_divX,qeq,coeff_add,coeff_map,coeff_map,coeff_C_mul,coeff_C_mul] at t
    dsimp only [A,a,B] at t
    rw [coeff_map,coeff_map,coeff_X_mul,coeff_C_mul] at t
    norm_num at t
    rw [ee,one_mul] at t
    exact_mod_cast (show (p.coeff 0:ℂ)*p.coeff 1-p.nextCoeff = 1-(f 2:ℂ) by linear_combination t)
  have char3 (m : p.coeff 0*p.coeff 1-p.nextCoeff = 2) :
      p.coeff 0*p.coeff 2-p.reverse.coeff 2-2*p.nextCoeff = 3-f 3 := by
    have t := la 3
    dsimp only [A,a] at t
    rw [Polynomial.map_mul,Polynomial.map_X,hx 2,he 1,he 0,hz,lcoeff_apply] at t
    dsimp only [A,a,B] at qeq
    rw [qeq] at t
    simp only [coeff_sub,coeff_smul,smul_eq_mul,coeff_divX,coeff_add,coeff_map,
      coeff_C_mul,coeff_X_mul] at t
    norm_num at t
    have ee : (p.coeff 0:ℂ)*p.coeff 0 = 1 := by rcases hc with h|h <;> norm_num [h]
    have v : (p.coeff 0:ℂ)*p.coeff 1 = 2 + p.nextCoeff := by
      exact_mod_cast (show p.coeff 0*p.coeff 1 = 2 + p.nextCoeff by omega)
    simp only [ee,v] at t
    exact_mod_cast (show (p.coeff 0:ℂ)*p.coeff 2-p.reverse.coeff 2-2*p.nextCoeff =
      3-(f 3:ℂ) by linear_combination t)
  let b : ℕ → ℤ := fun n => if n=0 then 4 else 2*f n - f (n-1) - f (n+1)
  have bf (i : ℕ) : b (i+1) = 2*f (i+1) - f i - f (i+2) := by simp [b]
  exact ⟨L, f, b, hz, hx, lf, la, g0, g1, rfl, bf, no_period hz he hx lf bf hq hr hr' qr br,
    qeq ▸ qr, br,char2,char3⟩

lemma project_second {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)} {K : (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] ℝ}
    {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {E : (ℂ[X] →ₗ[ℂ] ℂ)} {r : ℝ} {f : ℕ → ℤ}
    (gr : ∀ i j, G (L i) (L j) = (f (i-j+(j-i)):ℂ))
    (hr : 0 < r) (gf : f 0 = 1) (g1 : f 1 = -1)
    (orth : ∀ i, G (L (i+1) - (r:ℂ) • L i) E = 0)
    (defK : ∀ x y, G x E = 0 → G y E = 0 → r*K x y = (G x y).re) :
    (∃ w : ℕ → (ℂ[X] →ₗ[ℂ] ℂ), ∀ i j,
        let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
        let t (p : ℕ) := r^p / (r+r^2+r^3)
        r*K (w i) (w j) = (f (i-j+(j-i)):ℝ)-t i*d j-t j*d i+
          t i*t j*(-1+2*(f 2:ℝ))) := by
  let z := L 1 + L 2 + L 3
  let t (i : ℕ) := r^i / (r+r^2+r^3)
  let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
  let w (i : ℕ) := L i - (t i:ℂ) • z
  have a (i : ℕ) : G (L i) E = (r:ℂ)^i*G (L 0) E := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := orth i
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,smul_eq_mul, ih] at h
      rw [sub_eq_zero.mp h, pow_succ]
      ring
  have b (i : ℕ) : G (w i) E = 0 := by
    dsimp only [w,z,t]
    simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul]
    rw [a i,a 1,a 2,a 3]
    push_cast
    have hn : (r:ℂ)+(r:ℂ)^2+(r:ℂ)^3 ≠ 0 := by
      exact_mod_cast (show r+r^2+r^3 ≠ 0 by positivity)
    rw [pow_one, ← add_mul, ← add_mul, ← mul_assoc, div_mul_cancel₀ _ hn, sub_self]
  have c : G z z = -1+2*(f 2:ℂ) := by
    dsimp only [z]
    simp only [map_add, LinearMap.add_apply, gr]
    norm_num [gf,g1]
    ring
  have dx (i : ℕ) : G (L i) z = (d i:ℂ) := by
    dsimp only [z,d]
    simp only [map_add,gr]
    push_cast
    rfl
  have dy (i : ℕ) : G z (L i) = (d i:ℂ) := by
    dsimp only [z,d]
    simp only [map_add,LinearMap.add_apply,gr]
    push_cast
    rw [add_comm (1-i), add_comm (2-i),add_comm (3-i)]
  refine ⟨w,?_⟩
  intro i j
  rw [defK _ _ (b i) (b j)]
  have h : G (w i) (w j) = (((f (i-j+(j-i)):ℝ)-t i*d j-t j*d i+
          t i*t j*(-1+2*(f 2:ℝ)) : ℝ):ℂ) := by
    dsimp only [w]
    simp only [map_sub,LinearMap.sub_apply,map_smul,map_smulₛₗ,
      LinearMap.smul_apply,smul_eq_mul,gr,dx,dy,c,Complex.conj_ofReal]
    push_cast
    ring
  rw [h,Complex.ofReal_re]

-- The moment construction for an arbitrary input polynomial

lemma no_inverse_root {θ σ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ) (hl : 2 < σ+σ⁻¹) (hu : σ+σ⁻¹ < 3)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0) :
    aeval σ⁻¹ (minpoly ℤ θ).reverse ≠ 0 := by
  have ps : 0 < σ := by linarith
  have hq := (two_roots (minpoly.monic h.1) hs e hz).1
  have np := not_reciprocal h e hs hl hu hz
  intro he
  have hr := reverse_point ps.ne' (minpoly ℤ θ)
  rw [he, zero_mul] at hr
  have eq : σ = θ := by
    by_contra ne
    have := h.2.2 σ (by rw [aeval_def, ← eval_map, evalCM, ← hr, Complex.ofReal_zero])
      (Complex.ofReal_injective.ne ne)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ps] at this
    linarith
  rw [map_add, map_mul, map_mul, he, mul_zero, add_zero, aeval_X] at hq
  exact np (eq ▸ (mul_eq_zero.mp hq).resolve_left (inv_ne_zero ps.ne'))

lemma small_pair {θ σ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ) (hl : 2 < σ+σ⁻¹) (hu : σ+σ⁻¹ < 3)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0) :
    let p := minpoly ℤ θ
    let A := (X*(C (p.coeff 0)*p)).map (algebraMap ℤ ℂ)
    let B := p.reverse.map (algebraMap ℤ ℂ)
    eval (↑(θ⁻¹:ℝ):ℂ) A ≠ 0 ∧ eval (↑(θ⁻¹:ℝ):ℂ) B = 0 := by
  have ht : 0 < θ := lt_trans zero_lt_one h.2.1
  have he : (minpoly ℤ θ).coeff 0 ≠ 0 := by omega
  constructor
  · rw [evalCM]
    apply Complex.ofReal_ne_zero.mpr
    rw [map_mul, map_mul, aeval_X, aeval_C]
    exact mul_ne_zero (inv_ne_zero ht.ne') (mul_ne_zero (by change (((minpoly ℤ θ).coeff 0):ℝ) ≠ 0; exact_mod_cast he)
      (not_reciprocal h e hs hl hu hz))
  · rw [evalCM]
    have hx := reverse_point ht.ne' (minpoly ℤ θ)
    rw [minpoly.aeval] at hx
    rw [(mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ ht.ne'), Complex.ofReal_zero]

set_option maxHeartbeats 1200000 in
lemma moment_bridge {θ σ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ) (hl : 2 < σ+σ⁻¹) (hu : σ+σ⁻¹ < 3)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0) :
    let s := σ+σ⁻¹
    let r := σ⁻¹
    ∃ (f b : ℕ → ℤ) (K : (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] ℝ)
       (v : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)) (W : (ℂ[X] →ₗ[ℂ] ℂ)),
      f 0 = 1 ∧ f 1 = -1 ∧ b 0 = 4 ∧
      (∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2)) ∧
      (∀ k N : ℕ, 0 < k → (∀ i, N ≤ i → b (i+k) = b i) → False) ∧
      (∀ x, 0 ≤ K x x) ∧ (∀ x y, K x y = K y x) ∧
      (∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i))) ∧
      K W W = (2*θ-s)/(1-(θ⁻¹)^2) ∧
      K (v 0) W = θ+1 ∧ K (v 1) W = -(f 2:ℝ)-s+θ⁻¹ ∧
      (∃ w : ℕ → (ℂ[X] →ₗ[ℂ] ℂ), ∀ i j,
        let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
        let t (p : ℕ) := r^p / (r+r^2+r^3)
        r*K (w i) (w j) = (f (i-j+(j-i)):ℝ)-t i*d j-t j*d i+
          t i*t j*(-1+2*(f 2:ℝ))) ∧
      (∀ i, K (v (i+1)) W = θ⁻¹*K (v i) W + ((b (i+1):ℝ)+(s-2)*f (i+1))) ∧
      (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff = 1-f 2 ∧
      ((minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff = 2 →
       (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 2-(minpoly ℤ θ).reverse.coeff 2-2*(minpoly ℤ θ).nextCoeff = 3-f 3) := by
  let r := σ⁻¹
  let s := σ+r
  let u := θ⁻¹
  have ht : 0 < θ := lt_trans zero_lt_one h.2.1
  have ps : 0 < σ := by linarith
  have hr : 0 < r := inv_pos.mpr ps
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ hs
  have ss : 1 + r*r = r*s := by
    dsimp only [s, r]
    rw [mul_add, inv_mul_cancel₀ ps.ne']
  let p := minpoly ℤ θ
  let B := p.reverse.map (algebraMap ℤ ℂ)
  let A := (X*(C (p.coeff 0)*p)).map (algebraMap ℤ ℂ)
  obtain ⟨L,f,b,h0,hx,lf,la,g0,g1,b0,bf,np,qr,br,cm,cm3⟩ :=
    coeff_data (minpoly.monic h.1) e hr hr' (two_roots (minpoly.monic h.1) hs e hz).1
      (no_inverse_root h e hs hl hu hz)
  let S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)) :=
    { toFun := fun L => L.comp (LinearMap.mulLeft ℂ X)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sh : ∀ M t, S M t = M (X*t) := fun _ _ => rfl
  have gz : S (L 0) = 0 := by
    apply LinearMap.ext
    intro t
    rw [sh, h0, lcoeff_apply, coeff_X_mul_zero]
    rfl
  have gh : ∀ i, S (L (i+1)) = L i := fun i => LinearMap.ext (hx i)
  obtain ⟨G, sy, gg, gp⟩ := kernel_red h S sh
  have gt : ∀ M N, G M N - G (S M) (S N) = M B * conj (N B) - M A * conj (N A) := by
    intro M N
    rw [gg]
    change M B * conj (N B) - _ = _
    congr 1
    dsimp only [A, p]
    rcases e with ep|ep <;> rw [ep] <;> simp
  have gr := gram_eq gt gz gh lf la g0
  obtain ⟨nn, orth, gE⟩ := at_small_zero sh gt gz gh lf la g0 hr hr' qr
  have nz : G (L 0) (leval (r:ℂ)) ≠ 0 := by
    rw [gE, leval_apply]
    exact (_root_.map_ne_zero (starRingEnd ℂ)).mpr br
  obtain ⟨K,pos,sym,defK⟩ := pos_real sy _ _ nz (gp _ nn br) hr
  have eu : 0 < u := inv_pos.mpr ht
  have eu' : u < 1 := inv_lt_one_of_one_lt₀ h.2.1
  obtain ⟨ua,ub⟩ := small_pair h e hs hl hu hz
  obtain ⟨W,wn,wv,w0,w1,wseq⟩ :=
    root_vector sh gt gz gh lf la g0 eu eu' (mul_inv_cancel₀ ht.ne') ss g1 sy qr ua ub
  let v (i : ℕ) := L (i+1) - (r:ℂ) • L i
  refine ⟨f,b,K,v,W,g0,g1,b0,bf,np,pos,sym,?_,?_,?_,?_,project_second gr hr g0 g1 orth defK,?_,cm,cm3⟩
  · intro i j
    apply mul_left_cancel₀ hr.ne'
    rw [defK _ _ (orth i) (orth j), filtered_eq gr g0 b0 bf g1 ss]
    apply Complex.ofReal_injective
    rw [show (r:ℂ) * ((b (i-j+(j-i)):ℂ) + ((s:ℂ)-2)*f (i-j+(j-i))) =
      ((r * ((b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i))) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  · apply mul_left_cancel₀ hr.ne'
    rw [defK _ _ wn wn, wv]
    have h : (r:ℂ)*(2*θ-s)/(1-(u:ℂ)^2) = ((r*((2*θ-s)/(1-u^2)):ℝ):ℂ) := by push_cast;ring
    rw [h, Complex.ofReal_re]
  · apply mul_left_cancel₀ hr.ne'
    rw [defK _ _ (orth 0) wn, w0]
    simp
  · apply mul_left_cancel₀ hr.ne'
    rw [defK _ _ (orth 1) wn, w1]
    simp [s,r,u]

  · intro i
    have hw := wseq i
    apply mul_left_cancel₀ hr.ne'
    have d := defK _ _ (orth (i+1)) wn
    have p := defK _ _ (orth i) wn
    have z := congrArg Complex.re hw
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.intCast_re] at z
    change r*K (v (i+1)) W = r*(u*K (v i) W + _)
    rw [d,bf]
    push_cast
    linear_combination z - u*p

-- Bounds from two and three vectors

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

include pos sym in
lemma gram_zero (x y : V) (h : K x x = 0) : K x y = 0 := by
  by_contra hn
  have aux := pos (y - ((1+K y y)/(2*K x y)) • x)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h,
     sym y x, mul_zero, sub_zero] at aux
  have hx : 2*K x y ≠ 0 := mul_ne_zero two_ne_zero hn
  have ee : ((1+K y y)/(2*K x y))*K x y = (1+K y y)/2 := by field_simp
  linarith

include pos sym in
lemma gram_two (x w : V) : (K x w)^2 ≤ K x x * K w w := by
  rcases (pos x).eq_or_lt with h|h
  · rw [gram_zero pos sym x w h.symm, ← h]
    simp
  have p := pos (K x x • w - K x w • x)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, sym w x] at p
  apply le_of_mul_le_mul_left _ h
  linarith

include pos sym in
lemma gram_three_orthog (x y w : V) (e : K x y = 0) :
    0 ≤ K x x * K y y * K w w - K y y * (K x w)^2 - K x x * (K y w)^2 := by
  rcases (pos x).eq_or_lt with h|h
  · rw [gram_zero pos sym x w h.symm, ← h]
    simp
  rcases (pos y).eq_or_lt with g|g
  · rw [gram_zero pos sym y w g.symm, ← g]
    simp
  have p := pos ((K x x * K y y) • w - (K y y * K x w) • x - (K x x * K y w) • y)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
     sym w x, sym w y, sym y x, e] at p
  apply nonneg_of_mul_nonneg_right _ (mul_pos h g)
  linarith

include pos sym in
lemma gram_three (x y w : V) (a b c d z : ℝ)
    (hx : K x x = a) (hy : K y y = a) (hxy : K x y = b)
    (hw : K x w = c) (hg : K y w = d) (hz : K w w = z) :
    0 ≤ (a^2 - b^2)*z - a*(c^2 + d^2) + 2*b*c*d := by
  have e : K (x+y) (x-y) = 0 := by
    simp only [map_add, map_sub, LinearMap.add_apply, sym y x, hx,hy,hxy]
    ring
  have p := gram_three_orthog pos sym _ _ w e
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,sym y x,hx,hy,hxy,
    hw,hg,hz] at p
  linarith
end

lemma determinant_bounds {x s m : ℝ} (hx : 1 < x) (hs : 2 < s)
    (ne : x^2-s*x+1 ≠ 0)
    (h2 : (x+1)^2 ≤ (s+2)*((2*x-s)/(1-(x⁻¹)^2)))
    (h3 : 0 ≤ ((s+2)^2-(m-(s+2))^2)*((2*x-s)/(1-(x⁻¹)^2)) -
      (s+2)*((x+1)^2+(m-1-s+x⁻¹)^2)+2*(m-(s+2))*(x+1)*(m-1-s+x⁻¹)) :
    0 < x^2-s*x+1 ∧ x^2 ≤ (s+2)*x+1 ∧
      (x-1)*(x^2-s*x+1) ≤ m*x ∧ m*x ≤ 2*(x^2-1) := by
  have hx0 : 0 < x := by linarith
  have xs : 0 < x^2-1 := by nlinarith
  let d := x^2-s*x+1
  let v := (s+2)*x+1-x^2
  have hd : d*v ≥ 0 := by
    have eq : d*v = (x^2-1)*((s+2)*((2*x-s)/(1-(x⁻¹)^2))-(x+1)^2) := by
      rw [show 1-(x⁻¹)^2=(x^2-1)/x^2 from by field_simp]
      dsimp [d,v]
      field_simp
      ring
    rw [eq]
    exact mul_nonneg xs.le (sub_nonneg.mpr h2)
  have ds : d+v = 2*(x+1) := by dsimp [d,v];ring
  have dp : 0 < d := by
    rcases lt_or_gt_of_ne ne with h|h
    · change d < 0 at h
      exact False.elim ((not_lt_of_ge hd) (mul_neg_of_neg_of_pos h (by linarith)))
    exact h
  have vp : 0 ≤ v := nonneg_of_mul_nonneg_right hd dp
  have e2 : 0 < 2*x-s := by
    have h : 0 < x*(2*x-s) := by dsimp [d] at dp;linarith
    exact pos_of_mul_pos_right h hx0.le
  let a := (x-1)*d-m*x
  let c := (s+2)*(x+1)*d-m*x*(2*x-s)
  have ac : a*c ≤ 0 := by
    have eq : - (a*c) = x^2*(x^2-1)*(((s+2)^2-(m-(s+2))^2)*((2*x-s)/(1-(x⁻¹)^2)) -
      (s+2)*((x+1)^2+(m-1-s+x⁻¹)^2)+2*(m-(s+2))*(x+1)*(m-1-s+x⁻¹)) := by
      rw [show 1-(x⁻¹)^2=(x^2-1)/x^2 from by field_simp]
      dsimp [a,c,d]
      field_simp
      ring
    exact neg_nonneg.mp (eq.symm ▸ mul_nonneg (by positivity) h3)
  have eq : c-(2*x-s)*a=2*(d*v) := by dsimp [a,c,v,d];ring
  have ha : a ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge ac) (mul_pos h (by linarith [mul_pos e2 h]))
  have hc : 0 ≤ c := by
    by_contra! h
    have h' : a < 0 := neg_of_mul_neg_right (by linarith : (2*x-s)*a<0) e2.le
    exact (not_lt_of_ge ac) (mul_pos_of_neg_of_neg h' h)
  have ee : c + (s-2)*(x+1)*v = (2*x-s)*(2*(x^2-1)-m*x) := by dsimp [c,d,v];ring
  refine ⟨dp,sub_nonneg.mp vp,sub_nonpos.mp ha,?_⟩
  have h := add_nonneg hc (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) (by linarith : 0 ≤ x+1)) vp)
  rw [ee] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h e2)

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)

include pos sym h0 h1 b0 bf ip in
lemma short_limits (hx : 1 < x) (hs : 2 < s) (ne : x^2-s*x+1 ≠ 0)
    (ww : K W W = (2*x-s)/(1-(x⁻¹)^2)) (w0 : K (v 0) W = x+1)
    (w1 : K (v 1) W = -(f 2:ℝ)-s+x⁻¹) :
    let m := (b 1:ℝ)+4
    0 < x^2-s*x+1 ∧ x^2 ≤ (s+2)*x+1 ∧
      (x-1)*(x^2-s*x+1) ≤ m*x ∧ m*x ≤ 2*(x^2-1) := by
  have d (i : ℕ) : K (v i) (v i) = s+2 := by
    rw [ip, Nat.sub_self, zero_add, h0, b0]
    push_cast
    ring
  have e : K (v 0) (v 1) = (b 1:ℝ)+4-(s+2) := by
    rw [ip]
    change (b 1:ℝ)+(s-2)*(f 1:ℝ) = _
    rw [h1]
    push_cast
    ring
  have g : K (v 1) W = (b 1:ℝ)+4-1-s+x⁻¹ := by
    have r : b 1 = -3 - f 2 := by have := bf 0;norm_num at this;omega
    rw [w1,r]
    push_cast
    ring
  have p := gram_two pos sym (v 0) W
  rw [d, ww, w0] at p
  exact determinant_bounds hx hs ne p (gram_three pos sym _ _ _ _ _ _ _ _ (d 0) (d 1) e w0 g ww)

include pos sym h0 h1 b0 bf ip sl su in
lemma upper_b : b 1 ≤ 3 := by
  by_contra! h
  have d (i : ℕ) : K (v i) (v i) = s+2 := by
    rw [ip,Nat.sub_self,zero_add,h0,b0]
    push_cast
    ring
  have a (i : ℕ) : K (v i) (v (i+1)) = (b 1:ℝ)-(s-2) := by
    rw [ip, show i-(i+1)+(i+1-i) = 1 by omega,h1]
    push_cast
    ring
  have bb : b 1 = 4 := by
    by_contra hr
    have c := pos (v 0 - v 1)
    simp only [map_sub,LinearMap.sub_apply,sym (v 1) (v 0),d,a 0] at c
    have l : (5:ℝ) ≤ b 1 := by exact_mod_cast (show 5 ≤ b 1 by omega)
    linarith
  have ff : f 2 = -7 := by have := bf 0;norm_num at this;omega
  have w : K (v 0) (v 2) = (b 2:ℝ)-7*(s-2) := by
    rw [ip]
    change (b 2:ℝ) + (s-2)*(f 2:ℝ) = _
    rw [ff]
    push_cast
    ring
  have u : (b 2:ℝ) ≤ 4 := by
    have c := pos (v 0 - v 2)
    simp only [map_sub,LinearMap.sub_apply,sym (v 2) (v 0),d,w] at c
    by_contra! ht
    have l : (5:ℝ) ≤ b 2 := by exact_mod_cast (show 5 ≤ b 2 from Int.add_one_le_of_lt (by exact_mod_cast ht))
    linarith
  have p := gram_two pos sym (v 0+v 2) (v 1)
  simp only [map_add,LinearMap.add_apply,sym (v 2) (v 0),sym (v 2) (v 1),d,w,a 0,a 1,bb,Int.cast_ofNat] at p
  linarith [sq_pos_of_pos (sub_pos.mpr sl), mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ s+2)]
end

lemma separated {θ σ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ) (hl : 2 < σ+σ⁻¹) (hu : σ+σ⁻¹ < 3)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0) :
    θ^2-(σ+σ⁻¹)*θ+1 ≠ 0 := by
  have ht : θ ≠ σ := by
    intro q
    have hp : 0 < σ := by linarith
    have h0 := reverse_point hp.ne' (minpoly ℤ θ)
    rw [← q, minpoly.aeval] at h0
    have ht : 0 < θ := by linarith
    exact no_inverse_root h e hs hl hu hz (by rw [← q];exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ ht.ne'))
  have hl' := inv_lt_one_of_one_lt₀ hs
  have hu' := h.2.1
  have ho : σ ≠ 0 := by linarith
  rw [show θ^2-(σ+σ⁻¹)*θ+1=(θ-σ)*(θ-σ⁻¹) from by linear_combination -(mul_inv_cancel₀ ho)]
  exact mul_ne_zero (sub_ne_zero.mpr ht) (by linarith)

lemma coefficient_range {x s : ℝ} {k : ℤ} (hx : 1 < x) (su : s < 2+1321/50000)
    (hd : 0 < x^2-s*x+1)
    (hlo : (x-1)*(x^2-s*x+1) ≤ ((k:ℝ)+4)*x)
    (hhi : ((k:ℝ)+4)*x ≤ 2*(x^2-1)) (hu : k ≤ 3) :
    -3 ≤ k ∧ k ≤ 3 ∧ 5/4 < x ∧ x < 41/10 := by
  have hx0 : 0 < x := by linarith
  have hk := pos_of_mul_pos_left ((mul_pos (sub_pos.mpr hx) hd).trans_le hlo) hx0.le
  have kl : -3 ≤ k := by exact (show -4 < k by exact_mod_cast (by linarith : (-4:ℝ) < k))
  have kp : (-3:ℝ) ≤ k := by exact_mod_cast kl
  have ku : (k:ℝ) ≤ 3 := by exact_mod_cast hu
  refine ⟨kl,hu,?_,?_⟩
  · by_contra! g
    linarith [mul_le_mul_of_nonneg_right kp hx0.le, mul_le_mul_of_nonneg_left g hx0.le]
  · by_contra! g
    have a : (41:ℝ)/10-(2+1321/50000) ≤ x-s := by linarith
    have c : 0 < x*((x-1)*(x-s)-7)+x-1 := by
      have z := mul_le_mul (show 31/10 ≤ x-1 by linarith) a (by norm_num) (by linarith)
      have zz : 0 < (x-1)*(x-s)-7+3/5 := by linarith
      have y := mul_pos hx0 zz
      linarith
    linarith [mul_le_mul_of_nonneg_right ku hx0.le]

-- Packed exact evaluation of Toeplitz quadratic forms

lemma centered_digit {L A U T D : ℤ} (hp : 0 < T) (hd : D = 1152921504606846976)
    (hL : 2*|L| < T) (hA : 2*|A| < D) :
    (((2*(L+T*(A+D*U))+T)/(2*T)+576460752303423488)%D) - 576460752303423488 = A := by
  have l := abs_le.mp (le_refl |L|)
  have a := abs_le.mp (le_refl |A|)
  rw [show 2*(L+T*(A+D*U))+T = 2*L+T+(A+D*U)*(2*T) from by ring,
      Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add,add_right_comm,Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma sum64 {n : ℕ} (hn : n < 64) {g : ℕ → ℤ} {M : ℤ} (hm : 0 ≤ M)
    (hg : ∀ i ≤ n, |g i| ≤ M) :
    |∑ i ∈ Finset.range (n+1), g i| ≤ 64*M := by
  refine (Finset.abs_sum_le_sum_abs g _).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.range (n+1)) (fun i => |g i|) M
    (fun i hi => hg _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  rw [Finset.card_range, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((n+1 : ℕ):ℤ) ≤ 64) hm)

lemma sum64_cube {n : ℕ} (hn : n < 64) {g : ℕ → ℕ → ℕ → ℤ} {M : ℤ} (hm : 0 ≤ M)
    (hg : ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, |g i j k| ≤ M) :
    |∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1),
      g i j k| ≤ 64*(64*(64*M)) := by
  exact sum64 hn (by positivity) fun i hi => sum64 hn (by positivity)
    fun j hj => sum64 hn hm (hg i hi j hj)

set_option maxHeartbeats 1000000 in
lemma packed_triple {n : ℕ} (hn : n < 64) (x y z : ℕ → ℤ)
    (hx : ∀ i ≤ n, |x i| ≤ 512)
    (hy : ∀ i ≤ n, |y i| ≤ 512)
    (hz : ∀ i ≤ n, |z i| ≤ 65536)
    (D : ℤ) (hd : D = 1152921504606846976) :
    let I := Finset.range (n+1)
    let X := ∑ i ∈ I, x i * D^(n-i)
    let Y := ∑ i ∈ I, y i * D^i
    let Z := ∑ i ∈ I, z i * D^i
    (((2*(X*Y*Z)+D^n)/(2*D^n)+576460752303423488)%D) - 576460752303423488 =
      ∑ i ∈ I, ∑ j ∈ I, if j ≤ i then x i * y j * z (i-j) else 0 := by
  let I := Finset.range (n+1)
  let M (i j k : ℕ) := x i * y j * z k
  let a (i j k : ℕ) := n-i+j+k
  let lo (i j k : ℕ) := if a i j k < n then M i j k * D^(a i j k) else 0
  let mi (i j k : ℕ) := if a i j k = n then M i j k else 0
  let hi (i j k : ℕ) := if n < a i j k then M i j k * D^(a i j k - (n+1)) else 0
  let all3 (g : ℕ → ℕ → ℕ → ℤ) := ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, g i j k
  have pD : 0 < D := by omega
  have p : 0 < D^n := by positivity
  have bnd (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n) (k : ℕ) (hk : k ≤ n) :
      |M i j k| ≤ 17179869184 := by
    dsimp only [M]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hx i hi) (hy j hj) (abs_nonneg _) (by decide))
      (hz k hk) (abs_nonneg _) (by decide)
  have bma : 2*|all3 mi| < D := by
    have h : |all3 mi| ≤ 64*(64*(64*17179869184)) := by
      refine sum64_cube hn (by decide) ?_
      intro i hi j hj k hk
      dsimp only [mi]
      split
      · exact bnd i hi j hj k hk
      · decide
    omega
  have bla : 2*|all3 lo| < D^n := by
    have h : |all3 lo * D| ≤ 64*(64*(64*(17179869184*D^n))) := by
      dsimp only [all3,I]
      simp only [Finset.sum_mul]
      refine sum64_cube hn (by positivity) ?_
      intro i hi j hj k hk
      dsimp only [lo]
      split
      next he =>
        rw [mul_assoc, ← pow_succ, abs_mul, abs_of_pos (pow_pos pD _)]
        exact mul_le_mul (bnd i hi j hj k hk) (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ D) he)
          (by positivity) (by decide)
      simp
      positivity
    rw [abs_mul,abs_of_pos pD] at h
    rw [hd] at h p ⊢
    linarith only [h,p]
  have r (i j k : ℕ) :
      x i * D^(n-i) * (y j * D^j) * (z k * D^k) =
        lo i j k + D^n * (mi i j k + D * hi i j k) := by
    rw [show x i * D^(n-i) * (y j * D^j) * (z k * D^k) = M i j k * D^(a i j k)
        from by dsimp only [M,a];rw [pow_add,pow_add];ring]
    dsimp only [lo,mi,hi]
    rcases lt_trichotomy (a i j k) n with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h,mul_comm]
    rw [if_neg h.not_gt, if_neg h.ne', if_pos h, zero_add, zero_add]
    have u : D^(a i j k) = D^n * D * D^(a i j k - (n+1)) := by
      rw [←pow_succ, ←pow_add, Nat.add_sub_of_le h]
    rw [u]
    ring
  have e : (∑ i ∈ I, x i * D^(n-i))*(∑ i ∈ I, y i*D^i)*(∑ i ∈ I, z i * D^i) =
      all3 lo + D^n*(all3 mi + D*all3 hi) := by
    dsimp only [all3]
    rw [Finset.sum_mul,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul,r,mul_add,Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have eq : all3 mi = ∑ i ∈ I, ∑ j ∈ I, if j ≤ i then x i*y j*z (i-j) else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have ii : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : j ≤ i
    · have he (k : ℕ) : a i j k = n ↔ k = i-j := by dsimp [a];omega
      simp only [mi,he,Finset.sum_ite_eq',if_pos h,if_pos (show i-j ∈ I by
        apply Finset.mem_range.mpr;omega),M]
    have he (k : ℕ) : a i j k ≠ n := by dsimp [a];omega
    simp [mi,he,h]
  dsimp only
  rw [e, centered_digit p hd bla bma, eq]

lemma packed_forms {n : ℕ} (hn : n < 64) (x f : ℕ → ℤ)
    (hx : ∀ i ≤ n, |x i| ≤ 512)
    (hf : ∀ i ≤ n, |f i| ≤ 32768)
    (D : ℤ) (hd : D = 1152921504606846976) :
    let I := Finset.range (n+1)
    let X := ∑ i ∈ I, x i * D^(n-i)
    let Y := ∑ i ∈ I, x i * D^i
    let Z := ∑ i ∈ I, (if i = 0 then f i else 2*f i) * D^i
    let dig (a : ℤ) := ((2*a+D^n)/(2*D^n)+576460752303423488)%D-576460752303423488
    dig (X*Y*Z) = ∑ i ∈ I, ∑ j ∈ I, x i * x j * f (i-j+(j-i)) ∧
    dig (X*Z) + x 0*f 0 = 2*(∑ i ∈ I, x i*f i) := by
  let I := Finset.range (n+1)
  let z (i : ℕ) := if i = 0 then f i else 2*f i
  have bz (i : ℕ) (hi : i ≤ n) : |z i| ≤ 65536 := by
    have := hf i hi
    dsimp only [z]
    split
    · omega
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    omega
  constructor
  · refine (packed_triple hn x x z hx hx bz D hd).trans ?_
    let m (i j : ℕ) := if j ≤ i then x i*x j*z (i-j) else 0
    have h (i j : ℕ) : m i j + m j i = 2*(x i*x j*f (i-j+(j-i))) := by
      dsimp only [m,z]
      rcases lt_trichotomy i j with h|h|h
      · rw [if_neg h.not_ge, if_pos h.le, if_neg (by omega : j-i ≠ 0),
          Nat.sub_eq_zero_of_le h.le, Nat.zero_add]
        ring
      · subst j
        simp
        ring
      · rw [if_pos h.le, if_neg h.not_ge, if_neg (by omega : i-j ≠ 0),
          Nat.sub_eq_zero_of_le h.le, Nat.add_zero]
        ring
    have hh : (∑ i ∈ I, ∑ j ∈ I, m i j) + (∑ i ∈ I, ∑ j ∈ I, m j i) =
        2*(∑ i ∈ I, ∑ j ∈ I, x i * x j * f (i-j+(j-i))) := by
      simp only [←Finset.sum_add_distrib,Finset.mul_sum,h]
    rw [Finset.sum_comm (f := fun i j => m j i)] at hh
    change (∑ i ∈ I, ∑ j ∈ I, m i j) = _
    linarith
  · let y (i : ℕ) : ℤ := if i = 0 then 1 else 0
    have hy (i : ℕ) (_ : i ≤ n) : |y i| ≤ 512 := by dsimp [y];split <;> decide
    have p := packed_triple hn x y z hx hy bz D hd
    have ey : (∑ j ∈ I, y j * D^j) = 1 := by simp [y,I]
    have ez (i : ℕ) :
        (∑ j ∈ I, if j ≤ i then x i * y j * z (i-j) else 0) = x i*z i := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp [I])]
      · simp [y]
      intro j _ hj
      simp [y,hj]
    dsimp only at p ⊢
    simp only [show I = Finset.range (n+1) from rfl] at ey ez
    rw [ey,mul_one] at p
    rw [p]
    simp only [ez, Finset.mul_sum]
    have he (i : ℕ) : x i*z i = 2*(x i*f i) - (if i = 0 then x 0*f 0 else 0) := by
      dsimp only [z]
      by_cases h : i = 0
      · subst i; simp; ring
      · simp [h];ring
    simp only [he,Finset.sum_sub_distrib, Finset.sum_ite_eq',Finset.mem_range,
      Nat.zero_lt_succ, if_true, sub_add_cancel]

lemma go_forward (z : ℕ → ℕ) (n D : ℕ) :
    ((List.range (n+1)).foldl (fun a i => a+z i*D^i) 0 : ℕ) =
    ∑ i ∈ Finset.range (n+1), z i * D^i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append, List.foldl_cons,List.foldl_nil,
      ih, Finset.sum_range_succ _ (n+1)]

lemma go_backward (z : ℕ → ℕ) (n D : ℕ) :
    ((List.range (n+1)).foldl (fun a i => a*D+z i) 0 : ℕ) =
    ∑ i ∈ Finset.range (n+1), z i * D^(n-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      Finset.sum_range_succ (fun i => z i * D^(n+1-i)),Nat.sub_self,pow_zero,mul_one,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n+1-i=n-i+1 by omega,pow_succ,mul_assoc]

lemma unpack_pair (p g n D : ℕ) (hg : g < 256) :
    let z (i : ℕ) := (p/((2*g+1)^i))%(2*g+1)
    let I := List.range (n+1)
    let X := (I.foldl (fun a i => a*D+z i) 0 : ℕ)
    let Y := (I.foldl (fun a i => a+z i*D^i) 0 : ℕ)
    let W := (I.foldl (fun a i => a+g*D^i) 0 : ℕ)
    let x (i : ℕ) := (z i : ℤ)-g
    (∀ i, |x i| ≤ 512) ∧
    (X:ℤ)-W = ∑ i ∈ Finset.range (n+1), x i*(D:ℤ)^(n-i) ∧
    (Y:ℤ)-W = ∑ i ∈ Finset.range (n+1), x i*(D:ℤ)^i := by
  intro z I X Y W x
  have hw : (W:ℤ) = ∑ i ∈ Finset.range (n+1), (g:ℤ)*(D:ℤ)^i := by
    have h := go_forward (fun _ => g) n D
    dsimp only [W,I]
    rw [h]
    push_cast
    rfl
  refine ⟨?_,?_,?_⟩
  · intro i
    have h : z i < 2*g+1 := Nat.mod_lt _ (by omega)
    dsimp only [x]
    exact abs_le.mpr (by omega)
  · dsimp only [X,I,x]
    rw [go_backward,hw, ←Finset.sum_range_reflect (f := fun i => (g:ℤ)*(D:ℤ)^i)]
    simp only [Nat.add_sub_cancel, sub_mul,Finset.sum_sub_distrib]
    push_cast
    rfl
  · dsimp only [Y,I,x]
    rw [go_forward,hw]
    simp only [sub_mul,Finset.sum_sub_distrib]
    push_cast
    rfl

lemma shift_last (n : ℕ) (hn : 0 < n) (p b : ℕ → ℤ) (u : ℤ) :
    let I := Finset.range (n+1)
    let a (i : ℕ) := if i = n then u else b i
    (∑ i ∈ I, ∑ j ∈ I, p i * p j * b (i-j+(j-i))) =
      (∑ i ∈ I, ∑ j ∈ I, p i * p j * a (i-j+(j-i)))+2*p 0*p n*(b n-u) := by
  intro I a
  let v := p 0*p n*(b n-u)
  have h (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      p i*p j*b (i-j+(j-i)) =
        p i*p j*a (i-j+(j-i)) + ((if i = 0 then if j = n then v else 0 else 0) +
          (if i = n then if j = 0 then v else 0 else 0)) := by
    have h1 := Finset.mem_range.mp hi
    have h2 := Finset.mem_range.mp hj
    by_cases hz : i-j+(j-i) = n
    · rw [hz]
      rcases show (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [a,v,hn.ne',hn.ne] <;> ring_nf
    rw [show a (i-j+(j-i)) = b (i-j+(j-i)) from if_neg hz]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (h i hi))]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.sum_const_zero]
  simp [I,v]
  ring_nf

lemma strict_affine {s : ℝ} (sl : 2 < s) (su : s < 2+1321/50000) (A B : ℤ)
    (a : A ≤ 0) (b : 50000*A+1321*B ≤ 0) :
    (A:ℝ)+(s-2)*B ≤ 0 ∧ ((A:ℝ)+(s-2)*B = 0 → A = 0 ∧ B = 0) := by
  have ha : (A:ℝ) ≤ 0 := by exact_mod_cast a
  have hb : (50000:ℝ)*A+1321*B ≤ 0 := by exact_mod_cast b
  rcases lt_trichotomy (B:ℝ) 0 with h|h|h
  · have z : (A:ℝ)+(s-2)*B < 0 := by linarith [mul_neg_of_pos_of_neg (sub_pos.mpr sl) h]
    exact ⟨z.le,fun y => (z.ne y).elim⟩
  · rw [h,mul_zero,add_zero]
    exact ⟨ha,fun y => by exact_mod_cast (And.intro y h)⟩
  have z : (A:ℝ)+(s-2)*B < 0 := by linarith [mul_pos (sub_pos.mpr su) h]
  exact ⟨z.le,fun y => (z.ne y).elim⟩

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
  (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)

include pos sym ip sl su irr in
lemma dual_condition {n : ℕ} (hn : 0 < n) (p : ℕ → ℤ) (u : ℤ) :
    let I := Finset.range (n+1)
    let a (i : ℕ) := if i = n then u else b i
    let A := ∑ i ∈ I, ∑ j ∈ I, p i*p j*a (i-j+(j-i))
    let B := ∑ i ∈ I, ∑ j ∈ I, p i*p j*f (i-j+(j-i))
    A ≤ 0 → 50000*A+1321*B ≤ 0 → (A = 0 → B = 0 → (∑ i ∈ I, p i*f i) ≠ 0) →
      0 < p 0*p n*(b n-u) := by
  intro I a A B ha hb hc
  let y := ∑ i ∈ I, (p i:ℝ) • v i
  have eq : K y y = ((A+2*p 0*p n*(b n-u):ℤ):ℝ)+(s-2)*(B:ℝ) := by
    rw [show A+2*p 0*p n*(b n-u) = ∑ i ∈ I, ∑ j ∈ I, p i*p j*b (i-j+(j-i))
        from (shift_last n hn p b u).symm]
    dsimp only [y,B]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,ip,Int.cast_sum,Int.cast_mul,Finset.mul_sum, ←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring_nf
  obtain ⟨h,hh⟩ := strict_affine sl su A B ha hb
  by_contra! hle
  have hle' : (p 0:ℝ)*p n*((b n:ℝ)-u) ≤ 0 := by exact_mod_cast hle
  push_cast at eq
  have ky : K y y = 0 := by linarith [pos y]
  obtain ⟨aa,bb⟩ := hh (by linarith)
  apply hc aa bb
  apply irr ((∑ i ∈ I, p i*b i)-2*(∑ i ∈ I, p i*f i))
  have m := gram_zero pos sym y (v 0) ky
  rw [←m]
  simp only [y, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, ip,Nat.sub_zero,Nat.zero_sub, Nat.add_zero,Int.cast_sub, Int.cast_mul,
    Int.cast_sum,Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  push_cast
  ring_nf
end

-- Dual witnesses for excluded half-lines of integers

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)

include pos sym ip sl su irr h0 in
lemma edge_cut {n g : ℕ} (hn : 0 < n) (hu : n < 64) (hg : g < 256)
    (p : ℕ) (u sign : ℤ) {F B : ℤ} (hf : F = ∑ i ∈ Finset.range (n+1), (if i = 0 then f i else 2*f i)*(1152921504606846976:ℤ)^i)
    (hb : B = ∑ i ∈ Finset.range n, (if i = 0 then b i else 2*b i)*(1152921504606846976:ℤ)^i)
    (bl : ∀ i < n, |b i| ≤ 32768) (fl : ∀ i ≤ n, |f i| ≤ 32768)
    (ww : |u| ≤ 32768) :
    let D : ℕ := 1152921504606846976
    let z (i : ℕ) := (p/((2*g+1)^i))%(2*g+1)
    let I := List.range (n+1)
    let X := (I.foldl (fun a i => a*D+z i) 0 : ℕ)
    let Y := (I.foldl (fun a i => a+z i*D^i) 0 : ℕ)
    let W := (I.foldl (fun a i => a+g*D^i) 0 : ℕ)
    let x (i : ℕ) := (z i : ℤ)-g
    let H := (D:ℤ)^n
    let dig (a : ℤ) := ((2*a+H)/(2*H)+576460752303423488)%1152921504606846976-576460752303423488
    let V := ((X:ℤ)-W)*((Y:ℤ)-W)
    let A := dig (V*(B+2*u*H))
    let C := dig (V*F)
    (decide (0 < sign*x 0*x n) &&
      decide (A ≤ 0) && decide (50000*A+1321*C ≤ 0) &&
        (decide (A ≠ 0) || decide (C ≠ 0) || decide (dig (((X:ℤ)-W)*F)+x 0 ≠ 0)))
      = true → 0 < sign*(b n-u) := by
  intro D z I X Y W x H dig V A C h
  simp only [Bool.and_eq_true,Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,ha⟩,hc⟩,hd⟩ := h
  obtain ⟨hx,ex,ey⟩ := unpack_pair p g n D hg
  let a (i : ℕ) := if i = n then u else b i
  have hb' (i : ℕ) (hi : i ≤ n) : |a i| ≤ 32768 := by
    dsimp only [a];split
    · exact ww
    · exact bl _ (by omega)
  have he : B+2*u*H =
      ∑ i ∈ Finset.range (n+1), (if i = 0 then a i else 2*a i)*(D:ℤ)^i := by
    rw [Finset.sum_range_succ, hb,if_neg hn.ne',show a n = u from if_pos rfl]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have e : a i = b i := if_neg (Finset.mem_range.mp hi).ne
    rw [e]
    rfl
  have cx (i : ℕ) (_ : i ≤ n) : |x i| ≤ 512 := hx i
  have a1 := (packed_forms hu x a cx hb' (D:ℤ) rfl).1
  have c1 := (packed_forms hu x f cx fl (D:ℤ) rfl).1
  have c2 := (packed_forms hu x f cx fl (D:ℤ) rfl).2
  have hf' : F = ∑ i ∈ Finset.range (n+1), (if i = 0 then f i else 2*f i)*(D:ℤ)^i := hf
  rw [←ex, ←ey, ←he] at a1
  rw [←ex, ←ey, ←hf'] at c1
  rw [←ex, ←hf',h0,mul_one] at c2
  have aa : A = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
      x i*x j*a (i-j+(j-i)) := a1
  have cc : C = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
      x i*x j*f (i-j+(j-i)) := c1
  have pc : 0 < x 0*x n*(b n-u) := by
    apply dual_condition pos sym ip sl su irr hn
    · rw [←aa]; exact ha
    · rw [←aa, ←cc];exact hc
    · rw [←aa, ←cc]
      intro au cu zf
      rcases hd with (hd|hd)|hd
      · exact hd au
      · exact hd cu
      apply hd
      rw [zf, mul_zero] at c2
      exact c2
  have result := mul_pos hp pc
  exact pos_of_mul_pos_left (by linear_combination result :
      0 < sign*(b n-u)*(x 0*x n)^2) (sq_nonneg _)
end

lemma bits_prefix {b f : ℕ → ℤ} (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
    (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2)) (n : ℕ) :
    let l := (List.range n).map fun i => b (i+1)
    let step := fun (a : ℤ × ℤ × ℤ × ℤ × ℤ × Bool) (y : ℤ) =>
      let (p,c,F,B,t,h) := a
      let d := 2*c-p-y
      let v := t*1152921504606846976
      (c,d,F+2*d*v,B+2*y*t,v,h && decide (y.natAbs ≤ 32768) && decide (d.natAbs ≤ 32768))
    let F := ∑ i ∈ Finset.range (n+2), (if i = 0 then f i else 2*f i)*(1152921504606846976:ℤ)^i
    let B := ∑ i ∈ Finset.range (n+1), (if i = 0 then b i else 2*b i)*(1152921504606846976:ℤ)^i
    ∃ h : Bool, l.foldl step ((1,-1,1-2*(1152921504606846976:ℤ),4,1152921504606846976,true) : ℤ × ℤ × ℤ × ℤ × ℤ × Bool) =
      (f n,f (n+1),F,B,(1152921504606846976:ℤ)^(n+1),h) ∧
      (h = true → (∀ i < n+1, |b i| ≤ 32768) ∧ (∀ i ≤ n+1, |f i| ≤ 32768)) := by
  induction n with
  | zero =>
    refine ⟨true,?_,?_⟩
    · norm_num [Finset.sum_range_succ,h0,h1,b0]
    · intro _
      constructor <;> intro i hi <;> interval_cases i <;> norm_num [h0,h1,b0]
  | succ n ih =>
    obtain ⟨ok,e,z⟩ := ih
    let u := ok && decide ((b (n+1)).natAbs ≤ 32768) && decide ((f (n+2)).natAbs ≤ 32768)
    refine ⟨u,?_,?_⟩
    · have eq : 2*f (n+1)-f n-b (n+1) = f (n+2) := by linarith [bf n]
      dsimp only at e ⊢
      rw [List.range_succ, List.map_append, List.foldl_append, e, List.map_singleton, List.foldl_cons,
        List.foldl_nil, Finset.sum_range_succ (fun i => (if i = 0 then f i else 2*f i)*(1152921504606846976:ℤ)^i) (n+2),
        Finset.sum_range_succ (fun i => (if i = 0 then b i else 2*b i)*(1152921504606846976:ℤ)^i) (n+1)]
      dsimp only
      rw [eq, if_neg (by omega : n+2 ≠ 0), if_neg (by omega : n+1 ≠ 0), pow_succ _ (n+1)]
    · intro h
      simp only [u,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨eb,ef⟩ := z h.1.1
      constructor
      · intro i hi
        rcases lt_or_eq_of_le (show i ≤ n+1 by omega) with h'|rfl
        · exact eb i h'
        · exact abs_le.mpr (by omega)
      · intro i hi
        by_cases h' : i ≤ n+1
        · exact ef i h'
        · rw [show i = n+2 by omega];exact abs_le.mpr (by omega)

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)

include pos sym ip sl su irr h0 h1 b0 bf in
lemma row_valid :
    let step := fun (a : ℤ × ℤ × ℤ × ℤ × ℤ × Bool) (y : ℤ) =>
      let (p,c,F,B,t,h) := a
      let d := 2*c-p-y
      let v := t*1152921504606846976
      (c,d,F+2*d*v,B+2*y*t,v,h && decide (y.natAbs ≤ 32768) && decide (d.natAbs ≤ 32768))
    let test := fun (n g p : ℕ) (u sign F B : ℤ) =>
      let D : ℕ := 1152921504606846976
      let z (i : ℕ) := (p/((2*g+1)^i))%(2*g+1)
      let I := List.range (n+1)
      let X := (I.foldl (fun a i => a*D+z i) 0 : ℕ)
      let Y := (I.foldl (fun a i => a+z i*D^i) 0 : ℕ)
      let W := (I.foldl (fun a i => a+g*D^i) 0 : ℕ)
      let x (i : ℕ) := (z i : ℤ)-g
      let H := (D:ℤ)^n
      let dig (a : ℤ) := ((2*a+H)/(2*H)+576460752303423488)%1152921504606846976-576460752303423488
      let V := ((X:ℤ)-W)*((Y:ℤ)-W)
      let A := dig (V*(B+2*u*H))
      let C := dig (V*F)
      decide (0 < sign*x 0*x n) &&
        decide (A ≤ 0) && decide (50000*A+1321*C ≤ 0) &&
          (decide (A ≠ 0) || decide (C ≠ 0) || decide (dig (((X:ℤ)-W)*F)+x 0 ≠ 0))
    let row := fun (l : List ℤ) (c : ℕ) =>
      let a := l.foldl step ((1,-1,1-2*(1152921504606846976:ℤ),4,1152921504606846976,true) : ℤ × ℤ × ℤ × ℤ × ℤ × Bool)
      let n := l.length+1
      let lo := ((c%256:ℕ):ℤ)-128
      let hi := (((c/256)%256:ℕ):ℤ)-128
      let g := (c/65536)%256
      let h := (c/16777216)%256
      let w := (2*g+1)^(n+1)
      let p := (c/4294967296)%w
      let q := (c/4294967296)/w
      if a.2.2.2.2.2 && decide (n < 64) &&
          test n g p lo 1 a.2.2.1 a.2.2.2.1 &&
          test n h q hi (-1) a.2.2.1 a.2.2.2.1 then
        (List.range (hi-lo-1).toNat).map fun (i : ℕ) => l ++ [lo+1+(i:ℤ)]
      else [l]
    let pref := fun n : ℕ => (List.range n).map fun i => b (i+1)
    ∀ k c, ∃ j, pref j ∈ row (pref k) c := by
  intro step test row pref k c
  obtain ⟨ok,eq,safe⟩ := bits_prefix h0 h1 b0 bf k
  let n := k+1
  let lo := ((c%256:ℕ):ℤ)-128
  let hi := (((c/256)%256:ℕ):ℤ)-128
  let g := (c/65536)%256
  let h := (c/16777216)%256
  let p := (c/4294967296)%((2*g+1)^(n+1))
  let q := (c/4294967296)/((2*g+1)^(n+1))
  let F := ∑ i ∈ Finset.range (k+2), (if i = 0 then f i else 2*f i)*(1152921504606846976:ℤ)^i
  let B := ∑ i ∈ Finset.range (k+1), (if i = 0 then b i else 2*b i)*(1152921504606846976:ℤ)^i
  have hlen : (pref k).length = k := by simp [pref]
  dsimp only [row]
  rw [hlen, show (pref k).foldl step _ = (f k,f n,F,B,(1152921504606846976:ℤ)^n,ok) from eq]
  split
  next valid =>
    have good : ok = true ∧ n < 64 ∧ test n g p lo 1 F B = true ∧ test n h q hi (-1) F B = true := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact ⟨valid.1.1.1,valid.1.1.2,valid.1.2,valid.2⟩
    obtain ⟨bl,fl⟩ := safe good.1
    have hg : g < 256 := Nat.mod_lt _ (by decide)
    have hh : h < 256 := Nat.mod_lt _ (by decide)
    have hu : |lo| ≤ 32768 := by dsimp [lo];exact abs_le.mpr (by omega)
    have hv : |hi| ≤ 32768 := by dsimp [hi];exact abs_le.mpr (by omega)
    have l : 0 < (1:ℤ)*(b n-lo) := edge_cut pos sym h0 ip sl su irr
      (Nat.succ_pos k) good.2.1 hg p lo 1 (F:=F) (B:=B) rfl rfl bl fl hu good.2.2.1
    have r : 0 < (-1:ℤ)*(b n-hi) := edge_cut pos sym h0 ip sl su irr
      (Nat.succ_pos k) good.2.1 hh q hi (-1) (F:=F) (B:=B) rfl rfl bl fl hv good.2.2.2
    refine ⟨k+1,List.mem_map.mpr ⟨(b n-lo-1).toNat,?_,?_⟩⟩
    · apply List.mem_range.mpr
      change (b n-lo-1).toNat < (hi-lo-1).toNat
      omega
    · change pref k ++ [lo+1+↑(b n-lo-1).toNat] = pref (k+1)
      rw [show lo+1+↑(b n-lo-1).toNat = b n by omega]
      simp [pref,List.range_succ,n]
  · exact ⟨k,List.mem_singleton_self _⟩
end

lemma follow_cuts (leaf roots : List (List ℤ)) (pref : ℕ → List ℤ)
    (row : List ℤ → ℕ → List (List ℤ))
    (h : ∀ k c, ∃ j, pref j ∈ row (pref k) c) (st : pref 1 ∈ roots) :
    let run := fun (k : ℕ) (st : List (List ℤ)) (w : ℕ) =>
      match st with
      | [] => []
      | a::l =>
        if w = 0 then
          if a ∈ leaf ∨ (k < a.length ∧ a ∈ roots) then l else a::l
        else row a (w-1) ++ l
    (∀ P : List ℤ → Prop,
      (∀ (a : List ℤ) (code : List ℕ), (code.foldl (run a.length) [a]).isEmpty = true → P a) →
      ∀ a ∈ roots, P a) → ∃ k, pref k ∈ leaf := by
  intro run ok
  by_contra no
  classical
  let S := roots.toFinset.filter (fun a => ∃ k, pref k = a)
  have sn : S.Nonempty := ⟨pref 1, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr st,1,rfl⟩⟩
  obtain ⟨a,ha,hh⟩ := S.exists_max_image List.length sn
  obtain ⟨ar,i,ai⟩ := Finset.mem_filter.mp ha
  let seen (l : List (List ℤ)) := ∃ k, pref k ∈ l
  have step (l : List (List ℤ)) (c : ℕ) (ch : seen l) : seen (run a.length l c) := by
    obtain ⟨k,hk⟩ := ch
    cases l with
    | nil => simp at hk
    | cons r u =>
      change ∃ j, pref j ∈ (if c = 0 then
          if r ∈ leaf ∨ (a.length < r.length ∧ r ∈ roots) then u else r::u
        else row r (c-1) ++ u)
      rcases List.mem_cons.mp hk with hr|hr
      · subst r
        by_cases hc : c = 0
        · rw [if_pos hc,if_neg]
          · exact ⟨k,List.mem_cons_self⟩
          rintro (hy|⟨hy,hr⟩)
          · exact no ⟨k,hy⟩
          exact hy.not_ge (hh _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,k,rfl⟩))
        rw [if_neg hc]
        obtain ⟨j,hj⟩ := h k (c-1)
        exact ⟨j,List.mem_append_left _ hj⟩
      · refine ⟨k,?_⟩
        split_ifs <;> simp [hr]
  have endp (code : List ℕ) (l : List (List ℤ)) (ch : seen l) :
      seen (code.foldl (run a.length) l) := by
    induction code generalizing l with
    | nil => exact ch
    | cons c t ih => exact ih _ (step l c ch)
  obtain ⟨code,hc⟩ := ok (fun a => ∃ code : List ℕ, (code.foldl (run a.length) [a]).isEmpty = true)
    (fun a code hc => ⟨code,hc⟩) a (List.mem_toFinset.mp ar)
  obtain ⟨k,hk⟩ := endp code [a] ⟨i,List.mem_singleton.mpr ai⟩
  rw [List.isEmpty_iff.mp hc] at hk
  contradiction

-- The finite cover starting at each of the two boundary values

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)

include pos sym ip sl su irr h0 h1 b0 bf in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
lemma edge_coverage (ha : b 1 = 3 ∨ b 1 = -3) :
    ∃ k : ℕ, ((List.range k).map fun i => b (i+1)) ∈ ([[3,2,1,0,-1,-1,-1,-1,-1,0,1,2,3,4,4,4,4,4],[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,2,3,4,4,4,4,4,4,4],[3,2,1,1,1,2,3,4,4,4,4,5,6,8,10,12,13,14],[3,2,1,1,2,3,4,4,4,4,4,4],[3,2,1,1,2,3,4,4,4,4,4,5,6,7],[3,2,1,1,2,3,4,5,5,5],[3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,3,4,4,4,4,4,5],[3,2,2,3,4,4,4,5,6,7,8,9],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,4,4,5,6,7,8,9,10,12,13,14],[3,3,3,3,3,3,4,4,5,6,7,8,9,11,12,13],[3,3,3,3,3,4,4,5,6,7,8,10,11,12],[3,3,3,3,3,4,4,5,6,7,8,10,11,13,15,17,20,24,28,33],[3,3,3,3,4,4,5,6,6,7,7],[3,3,4,4,4,5,6,6,7,9],[-3,1,1,-2,2,-1,0,1,-1,0],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-1,0,0],[-3,2,-2,2,-2,2,-1,1,-2,2,-1],[-3,2,-2,2,-1,0,1,-1,1,-2],[-3,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-3,2,-1,0,1,-2,2,-2,2,-2,2,-1,1,0,-1],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,0,0],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,0,-1,2,-2,3,-2,2],[-3,2,-1,0,1,-1,1,-1,1,-1,2,-2,2,-1,1,1,-1,2,-1,2,0,1],[-3,2,-1,0,1,-1,1,-1,1,0,0,0,0,0,1,-1,1,-1],[-3,2,-1,0,1,-1,1,-1,1,0,0,1,-2,3,-3],[-3,2,-1,0,1,-1,1,-1,2,-2,3,-3],[-3,2,-1,0,1,-1,1,0,-1,2,-2,3,-2,2,-1,1,1],[-3,2,-1,0,1,-1,1,0,0,0,0,0],[-3,2,-1,0,1,-1,2,-2,2,-2],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,2,-2,2],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,-1,2,-1,1,1],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,0,1,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,1,-1,2],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,1,-1,3,-2,3,-1,3,-1],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,1,-1,2],[-3,2,-1,1,-1,1,0,0,1,-1,2,-2],[-3,2,-1,1,-1,2,-2,2,-1,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,1,0,1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,-1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,0,0,2],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,3,-2,3,-1],[-3,2,-1,1,-1,2,-2,2,0,-1],[-3,2,-1,1,-1,2,-2,3,-3,3,-1],[-3,2,-1,1,0,-1,3,-3,3,-2],[-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3],[-3,3,-2,2,-1,2,-1,2,-1,2,0]] : List (List ℤ)) := by
  let rows : List ℤ → ℕ → List (List ℤ) :=
    let step := fun (a : ℤ × ℤ × ℤ × ℤ × ℤ × Bool) (y : ℤ) =>
      let (p,c,F,B,t,h) := a
      let d := 2*c-p-y
      let v := t*1152921504606846976
      (c,d,F+2*d*v,B+2*y*t,v,h && decide (y.natAbs ≤ 32768) && decide (d.natAbs ≤ 32768))
    let test := fun (n g p : ℕ) (u sign F B : ℤ) =>
      let D : ℕ := 1152921504606846976
      let z (i : ℕ) := (p/((2*g+1)^i))%(2*g+1)
      let I := List.range (n+1)
      let X := (I.foldl (fun a i => a*D+z i) 0 : ℕ)
      let Y := (I.foldl (fun a i => a+z i*D^i) 0 : ℕ)
      let W := (I.foldl (fun a i => a+g*D^i) 0 : ℕ)
      let x (i : ℕ) := (z i : ℤ)-g
      let H := (D:ℤ)^n
      let dig (a : ℤ) := ((2*a+H)/(2*H)+576460752303423488)%1152921504606846976-576460752303423488
      let V := ((X:ℤ)-W)*((Y:ℤ)-W)
      let A := dig (V*(B+2*u*H))
      let C := dig (V*F)
      decide (0 < sign*x 0*x n) &&
        decide (A ≤ 0) && decide (50000*A+1321*C ≤ 0) &&
          (decide (A ≠ 0) || decide (C ≠ 0) || decide (dig (((X:ℤ)-W)*F)+x 0 ≠ 0))
    let row := fun (l : List ℤ) (c : ℕ) =>
      let a := l.foldl step ((1,-1,1-2*(1152921504606846976:ℤ),4,1152921504606846976,true) : ℤ × ℤ × ℤ × ℤ × ℤ × Bool)
      let n := l.length+1
      let lo := ((c%256:ℕ):ℤ)-128
      let hi := (((c/256)%256:ℕ):ℤ)-128
      let g := (c/65536)%256
      let h := (c/16777216)%256
      let w := (2*g+1)^(n+1)
      let p := (c/4294967296)%w
      let q := (c/4294967296)/w
      if a.2.2.2.2.2 && decide (n < 64) &&
          test n g p lo 1 a.2.2.1 a.2.2.2.1 &&
          test n h q hi (-1) a.2.2.1 a.2.2.2.1 then
        (List.range (hi-lo-1).toNat).map fun (i : ℕ) => l ++ [lo+1+(i:ℤ)]
      else [l]
    row
  refine follow_cuts _ [[3,2,1,0,-1,-1,-1,-1,-1],[3,2,1,0,-1,-2],[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,0,0,0,0,0,0,0],[3,2,1,0,0,0],[3,2,1,0,-1],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,1,1,1,1],[3,2,1,1,1,1],[3,2,1,1,1],[3,2,1,1],[3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2],[3,2,2,2,2],[3,2,2],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3],[3,3,3,3,3,3],[3,3,3,3,3],[3,3,3],[3,3],[3],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2],[-3,2,-2,2,-2],[-3,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-3,2,-1,0,0,0,0,0,0,0,0,0],[-3,2,-1,0,1,-1,1,-1,1,-1],[-3,2,-1,0,1,-1,1],[-3,2,-1,0,1,-2],[-3,2,-1,0,0],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1],[-3,2,-1,1,-1,1,-1,1,-1,1],[-3,2,-1,1,-1,1,0],[-3,2,-1,1,-1],[-3,2,-2],[-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3],[-3,3,-2],[-3,3],[-3]] (fun n : ℕ => (List.range n).map fun i => b (i+1)) rows (row_valid pos sym h0 h1 b0 bf ip sl su irr) ?_ ?_
  · rcases ha with h|h <;> simp only [List.range_one,List.map_singleton,zero_add,h] <;> decide +kernel
  · intro P h
    refine List.forall_mem_cons.mpr ⟨h _ [74514132254128843352408447,154282082959344984555902,91404728592102365040556081022,1639173775142729086335549310,5731206093063436588037751678599038,1507965891149234651844153419333503,75149441690105751662535868799,7479376536056687278793858453111167,4856188471466233196622854710657407,17994871802993125057191682933119,449871959014965457728606774133119,231063757652919727883121085682263687551,6123361314047521334296934238010676175143295,7029249994876887066264745076248969599,3855007756659970793314751113953664,3909943485500534915359270502681928146256513,296764105561015386746593895268998309356127880066,4917034990924316059105941742159136844834636931,813375298673505267570150453116878239008132,976076478078336078846665469661001385092,15829943249699694028447854142704968163033729,18541992994294272982064558137486796409959061033091970,128760431178686242601921086320752263935722627,16126456546566600568473631971297996088575364,22462160814484529351485151200759260520649758704772,351776517927794170604770659316654563033729,105518950650255908482357699489745948803970,125606859159548655252030315722114435110854463947907,597276168424251467104939662079488300451204,17207407245241271337119533997219463489879377028,554840267322529052743492251740627104226902657,2522453371348818053983615735508933466620802,123121835937498137108553596796573771012211843,2393564037420612615661349828709746046772908554159492,11082781405306798839195220992979975642420446340,2605316664424966193823303454987289218,4193416720644488263979482118620059173505,71596031798662827203209797400313660146562,185625924395831327942028461616193669618173059,14463824380806079302422451830888074735457109380,8592721235350300261343830760057833179415684,273573150505551827997236981413689388466817,31370873963527859236026715645701087527810,7752757750120415024633472170373770840933507,7512196919720322156117657973167487092100,26006084303545178891180096455144674190438794372,12864586021336089664872248959236866689,20941841960567520867193694435389178754,1335107114381658467256704529615743583363,44210063461791556535731630983344471775872388,16397951846194276229968883095800219012,102813196910446209881306465881105175253866618044815877571973,159126170446747558324842981585355393,5291610409256135343271520987074757506,27065827876370205147689760882803508355,7642336485482768413703688062246345497877653390724,20378835909001695514884264935130500,2154969539410694805123848742383598974296963212936324,1692494085703454953734786,37874863783804998900679296,137202572333436936079605399936,265483927181698926291831086088576,717744905233543212005815648640,94847889574915397585862849233281,85182544630405620300333982122882,415697661888507305403831850010797114499,17074459395077592647345557954634220932,706813345049530059170477344132,994680904622776716445917363153917606004100,85816274721798044545204319022347760928132,6927795148425152014411261398212742440256900,0] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [51309775278932093,462069752999804797,366543779567434301309,602338017390436567700635518,2995383642063272664989823,855432677879534895965045120,1633860963555520949661059940993,14386009355461404843864613735631192962,3949854306850696203908252803,46724602512723927588610014609507716,380849837518577476817473602692,1122273029595308717408383,26090736034588858301710720,50991249316469375308910527105,1779231924757057267178349495170,285067097858618884430711356257436803,4701850737051613250904556931,106717840161743519272127615021057155,5030341120286251100209184212321376043907,9646265284001979011359752422532,504181681095708934272,2424599870510324678782,13385237092519793475616894,1829986340245650219892862,46011834590902937112969342,1504078330762514227363967,2630012310153948623819143086464,9211935808682263295975918915519105,1566021471578916384836674715288450,54454387465059862241784859262616707,1057916237417126525781965702532,291376595874466783185895530015327364,11625646693526158489962586210688,2002993616331829412254514840192,2720343350574291144801842725249,57183747771443016919800225104770,2000319971525171657998897734911106,16738860025289171022258951521155,70527751400106666661672813957,1271434436470980219300930027904,1364126335420675701957562892929,2466148615744309402399469175681,156966584594522180175334574359453074049,2943366057044777378055701882110593,87738703102410293256724137338110592,3540503000182176153610066336092946559,714946982404631934753660077969866623,2538834956368586801287291536446489218,57152010515333648516126381081732,1592109467706407215413035648,23445046343606811160297505408,180611639902785309287481729,212284181591019339808356607793614324610,221649155953095723496772622058626,156096731570689729130477855258595001218,113922012432784987523036714083976065,960638576593452060467080785396097,369968051108669058317354029712259,57147463673791556266661706368389,10153098875201385975503307244419,44885965919462061408639,4571549907764308773976637568,24601463750832782855408747137,29708895781812851644014298242,2880258644182220739963185759619,2630012310245938583868562179459,71405287034051385523251592922243,5731411969972522517532935043,898266329643789552313574720900,2008991166011049246719877643928963,66270919248025407026590657537299494720537463456643,22036489608986198198277973676453496196,1457467612667896949918665867468972246487791265088644,20897145027319473320920709,6954076231470189405301057333200518,142938069670522447574665560733418885,33568088720412934529] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [10462477803230285643277430127999999999999989247583093375,170582835962614396980251515750887202230800000000000000002583506878334,11196847752617912938870358822849956258936711466096623230,261561945080757141107012150639999999999999989247583093375,358897490662809385429589996877196051141098654000000000000000002583540432766,1769778689341611122737791521229364950818059054734282813192896125,7784872416576096195972371506162927668678247913300552604356468973600125,6539048627018928527800685753199999999999999989247583093375,516013078780136400926133451994098072555770000000000000000002583506878334,4937809858948960735471665248748378035487553189247417679486,163476215675473213195644053765999999999999999989247583093375,16716469789055019447164828141198517058370702359594971757669576165392255,4086905391886830329894235893829999999999999999989247583093375,1276348244791270022555511098737335494410039895373269250000000000000000002583573987198,2177574147776884326183499136885945368262829085619997026385534,102172634797170758247371570094149999999999999999989247583093375,1768330506477869603170647067877539067883243599694471250000000000000000002583557209982,2098817713042692757532160930021147140389738161085855504662225221680765,102989336145545224739871425933022819219043953231917446854607413299401293181,2554315869929268956184367616095749999999999999999989247583093375,4721842179012485653724698125590797999044956731250000000000000000002583506878334,960310199178252918500916619861027253226047404789583260720135806,63857896748231723904609582221103749999999999999999989247583093375,208293358488548746186836972256402874379923113596961198197699667592052607,1596447418705793097615241514621143749999999999999999989247583093375,103959362255820701239301740261517253648958369149813979387031250000000000000000002583573987198,16513506921904666892849229879218078790947803059507631544403219261259390,39911185467644827440381047660996343749999999999999999989247583093375,92307957644711344307400103959436642141620400044330277794531250000000000000000002583557209982,8893432754591706113779687859331855432872743951666752306789352570493,149845116981336130045443024405202553819477472324094049593614230008022180134269,997779636691120686009526240502247343749999999999999999989247583093375,7846176317718045963342891341704155709259036705672889084285156250000000000000000002583557209982,186762087846425828389373451242112297939558575131718164433911930781310,24944490917278017150238156257442877343749999999999999999989247583093375,949198557071594175730053638436101144939882336234298488315029610392880135362640954706198399,623612272931950428755953907660505402343749999999999999999989247583093375,57509798839604347664989653309225205645748828465240267003675450984082031250000000000000000002583607541630,82362080740397339899000898885774832130460190608495968198383702043098750,15590306823298760718898847697634802402343749999999999999999989247583093375,4818533081527460117436477551747765819017127536710190268435340332031250000000000000000002583557209982,1729603695545749596713987541489066582023638208459752176210691619161210493,220318472220582441102277914875562114346429965729146570904736942076048634668816175926660398461,0,33513439591074881504396091615113195688967065613790478374831047449356470352564102564102564102562012889987,145204507591326753080553404884741683100604039290542424243247504102948287822827009617586745125387333629406294393511987756780896224130,16439328498319312913359532578346564030174054318461127385455995090490006235108622586344784581129148666659953935491,13209735064199392535906830040837678606456394768910996224505497165658751547972118277094130218156574272451325793117143498974659972,8395181399116682567879821130563146186883442816445608750837202067378765778278411866329699158426756,16905041180463187251225670537481000693936040985949486412909828947107416547768908903612608916694026114642840014358414210,1719700491144266697496637797530276393059953910402392155437362628269880563702083548304782940459658213840880771,3583205033293451720524367030631587580860427222906419546014447968034769694010416666666666666666666661874140549,12374699774468216165591332221976925127773448768592897764520455713555908690382986525634765440142736876568026907522,4434855255278317177258355805607015258289017874635520715993097462360757389854664435933359195044103298712707,4733317288854194883634966997337546993810991913130349320103677957127100412694861620170764061750177891647513520437102740868,124833684749108484927191800610095274951111995083929770019217969809154503052616802618147972,162393079263760412103144329759760896633042776504907852564102564102564102561929003907,62833258516650110113277900545992516371475150794829137349688771738690970483450416705329328285308244493186,3137018864232194107257423908436581042636107622626364777233854195853094066381896758569906268377678979,1753324128725683436873286747895604303996834888570885209565029937032677104503420518852420502383784112483501288555908,49024439290693235163529586943571290225196521112912930536743876178809365688333180699780,6837048259157353912153741692180040491757121675644588217469082022905126818898516567423008998274,61552457420620279309354527821060951367576814479095592866417157962933389096013977671021972414497923,5125512273737510399223928756025814340318423977605077992478678385416666666666666666666661840586117,56504531067416148034328443742525756927395331348159249209468209527061925413531299550679368578,2327326358819967119343294885525767961813181805178349195926759338584002745396404599518084170883,4876768450204503048121517162543311679511236881201501289679026165035495576345296371802647601216421225756224708380036,1990877734529005016621367218266203311133311200746157713850122336758856227950879147140,17988170627913421596876305612665085269075220352564102564102564102561929003907,3362684950215987822534452131216053840384615916612093129104454472263892226198055151829890,5416259639109877539575257961912720088644052008829486655508180423640707963439773090947,8938641178383500731014518864694131450950451674899843298047389829291214422188225043227148160751600807333758340,2198115584402787243488206597801150564446907309928966334928334888963313652796879897732,31895334717470156564932537908627381320625408892153527358491344494123132522281862267778,1713383570187682999118319945207043432242802194838908731573125400499643221174620729190483075,29301552444552225151187200495140907534092877794156653385416666666666666666666661840586117,107836506807066424879801643622321678737873996448261184959675501953865652419667494863746,738072627708741578284732741600327502311766767635973227934903981715838011353302147,52950049559073919296578553210893758120480731969721001188026512277011256457431897821307026321013376388,461882783539749492047025357185265700169967555490793837110270731101795914539435140,2256122073941841094240038505211297645352564102564102564102561929003907,18004084938351068106002889008319513828591012334432712653316562985496729362989954,280542534978815515926908998203782485842899258977140007048857621438740530307,4378841367753614817215383298521837027609999665327574046543895661645767378303466618437073470852,97858697488151667345876642960811114837622883572910437537807921421323641914500] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [21838514780189819339104360857589247633425023,1054517881490195567195016811702363717503,1406936641410114005230855411923532652707271901823,2164536258492712848434097356800002583490101118,389550736500301112300122209200457344188030,1553342084634415963799020511369402170803061228159,12244632238593252833633581686784000002583506878334,31965649237555370847114866296307975290493,3736650447196410415056562919747427793901547781501,3633385249325021654934828045107199989247633425023,673454773202187395169830628433920000002583506878334,671278633644012307049771932176250132594302,2742675781249358044225535999989247583093375,5825515518672932842952870574127578100108749799295,68566894531246790221127679999989247583093375,2037200685754786231386132997710848000000002583506878334,296033878656045951857017830192734464611810942,10798996901184909775235222815600308654765003473535,112046037878278387821853396028554240000000002583506878334,6216711429377002740825311239445549102479277693,462968442740008789216763302327552709268282117736705916285,42854309082031169755528191999999989247583093375,6162532084114081819340586897742771200000000002583506878334,130550939949717170812815149934400044196620762750,1071357727050780848777640959999999989247583093375,124884384117142648426239607406086677358185778612633471,26783943176269529243888204799999999989247583093375,18641659554687728650246870400523569280000000000002583506878334,57572964754906724643005579283772374970834299747966,669598579406738271219441023999999999989247583093375,11342933038232000329590218357431825757846400000000000002583540432766,1209032259851226928471004607299303513215373517356669,94423990943264462109038442109983971039831083555732490124669,16739964485168456981097205119999999999989247583093375,56391020152196419951242100569794089232000000000000002583506878334,25389677445711766945803945711357794771476899493412478,418499112129211425530486025599999999999989247583093375,148103013696585926765043264419670084569522613405765125373823,0,148794090399595604182124327158677043132197210317409502838327017594508926092162,1251954202271274474705142979946384635952168174060147414180934671394283231901194224771,266591122662921118796843494863765780383168632916666666666666666666661807031685,224671050734086214323814062270564951312428849004678083528715674040754426512258,2525696766723875807270591565901879723844980874512945135539202405626835862659,32450894712350995383146756750366792931331030451569656409014009747764252852070245565828,7874202374894886775358544089499558160578215982641477889354029433988,246553877351748216623053094072992564102564102564102561929003907,623720940983554402279163226261763302274847153056993995972239350150851822466,2653536715449968372322272098282619676276923470769232382404744873091,2265662548911131245787873231257845394751077805730239920784124554198910485597095300,234047469994680952821607702545886216352124863382533647559783545406596,604741338319860566310473939892372926088118099436935963629850320012162,10878010310101415328100650091711564426640290962689004002704880530469782659,2936784078639009301688560989875664872666666666666666666661773477253,5736656306030955934543192659343909144185190853224313968339664077698,285880509464546604589111776748429702046977453017748972960898949022851,293693300012634226295315312024973818781727804098045224134138078266756,2917070906791549930349804341898863977633335380408732173272712324,205127353778328977575540102564102564102561895449475,211180476449290932693908531273548594360449916673939024634086274,2288936061001771318245793889031226043077553232382404761650307,2161397385098756521706295963021772036570554917619123268481337034116,17965881657851466790650208429690767042173295265738301122905220,34919020003978428188960996856902719871818714221723747202,23834955111439109081518753078153640605468729601006208131,2366961155699149509932330057908266666666666666661756700037,23994801589887761577638134395190938342791741810261044265858,340862807019141938810835071940881723202954168772761650307,229397052845423011218901658061737371338898882427687392216452,3101429091797010189232852206605140640724398540733382851134596,90144230769230572964102564102561878672259,661181930747529667194574511426142401173349401801968752952194,300949912900343576131343150587656844185093792420037763,64703504674287235966798086852738898116978199526985926020,1438316202645231825251309289005205092612569188820211806465262724,2754064134010140190322381272897497913346861794178,1747902699982416478388398494612244520067433603,12111836811059567194896032870381226666666666661823808901] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [258560550943703953043089425023,63300108034104466064778821503,91304856144922727319825777279,4844705390969286035991473323902,40364578554785477066422845054,221653268415187918100031462408831,718975671322846169623456546942,830093869012913928512341114749,14898525532201522114239540592253,102893351778731389908272820093759680446335,1674038006834255463918062325535032508287,187129454968126954138178075142422656,71624821136925688583658125034111,5936034499571805270837783473323902,17755619328325364596060775874174,2363935246164997478977361407633425023,1088472610210625679218971046272139135,1542604972164872917514455730997348762239,527855207069349329179770882583490101118,7826444565832274731003919596617342,98606356267569518236366624594662476972671,1338117200816837940501898854402583506878334,19544522302465964882570556174508326525,28462415897822332792961884803987911070547325,10394742800588050010952171509247616647807,8907761785093042541494272002583473323902,3451637563315069562507674196589510270,0,51711300990277743570946224499002488516688776299394,1604140334659881885670091130418795462002447010987541635,2463904890535288697904559737670034916093014828908905860,28663097649153022341515372136480077441500548,2473526663513597138648143215162359956716029155948434723055306116,293262755766036153100416211900616002104319640710657993095092995461,230769230768916742564102561878672259,76730587774773674267169220700009082374226818,2191371486724915237010785391285171792025650307,19959965459410842706960611110060437928046462340,26300092757035240069405226106823678985604,936111897930899523390784809849614459817425017002820996,7223008517909649923164862906171095717777262056872269037259097477,520979620156929696983897152484935171206305162444833666,426252754146827783822055801094244959363,15748722317874712141748307200682666666661890917765,815121822468874416681078591662228637753967490,70277773787148498251576712712324483,310275971277360450194816390571200549403002244,632184350896272366867779074532672900,59618724633603672847118070060628371204961764740,20897123664671661222179862581684955480263162889861,1697644327113831884979517983160924778705206923345566513268615,1686831452420320944345950451762728708789276215175,376148017572102561861895043,241409348394273069969598973972966769538,87914652303218533360935264028035,64632616729502826564346235476360781137284,33225932823062230209304192976260,5249033159492272170244811894379171281208708,20769001505982265998985755571884560516740,167855051524152748923490296258601377354966080400698682578190107780,40694464207197599532148855998917259869652870,4717275362694419312503620005701018583196246444168,2352189601583645642284248617682822,810950698811923511128938799794055,1439283083547461707047666746498,31345680421227525361009794,899998142847677808638087142429655938,1841567273727909782105618612865,87967329225289312124313938308530561,559999999624260266661689591429,3039576192267492827984922502,68056297651581136194751771267205255,3040271722773749218251283384422678046935176,1087873784535493470546809091097989] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [6597889927314489377407,53363846644653302579071,29466064124303737471,93384713601740798282661758,2304157498232693569191550,681107154519384556159,74514132403428933127864446,103695885542129511006077,90146375122405082922057341,23679999274601823419882438526,438399980642488716031233785983,10191794710021826155646336270720,70012122250201827847348925300376193,6254799692834868507486216278672002,76301505714244625635693358710654,2003012120918503079958892675199,71443504231326552880131061481856,532189596236662666443743621638488704,35494192405606276344330668048769,72228969595337533701531656295449475,80903613941778716335506836390015,137383928082282249597046915199,28595186691656271135366087040,91936959297526010179449038013057,2062415289220220980340744295449475,47729990816553998989034111,5446708703277833198181292408702,1866108365681729657244843646,0,213275902093773199256761191924610,4539987647484797603484556035459,1511416464773307512159267822431012228,2616803689737437713281973323140,4079817803478478499958114536883588,369206145957299989810286654817924,16172140800196332107404168887998448043396,758779671709481991261499277227741128197113220,47772987306598861771096043634517136305029055453436478596,3795587812990165114152691672456553916893062,51445420384759416425726625541298841684360,2429739407630062722677735093251061484426,50598765813585571438012680439018499920412183692,2322091911310773580902664070,15034647198196809797885593479,7430131564961861895043,68979634348354508071011201,71981934035491857286459327105,52468579995789549500677522049,64992867623447173796223877761,23671479589357654925398672259,18132196997945303100477900163,326771774212481466632026823361924,170607159219761627871151492,266795772614335111487187088278916,71364908827517936852716992235140,2879089029580626287643523245311363,406914670418184387110501939810338772139550999427,87428233076473267013172304525035140,178099998019860417990829594678051195073037700,76988732129195926903004359713879067810999928196,10819228243272991419564204268722850159437380880630220673328325025629573,71048045654310919254767228791176658001590847367,2345220240111726281947548557215622,83300486353142267862108613994842248,61166876034821493920662521478,38722165367330910616519810,619197281730350449794,562237607793366633401058234434434,94372472039943683951808447361,32047268478194076594927822864768,2630012310195321832572199338367,2802307335292827729584440714887038,7836415361021986740539392126,16787921542649403225964575555455,86200554710630400066588934529,382348247434289808412934529,1125598184156053965398136226691,1433599398816421689591429,202173726839764256646,8680183341946253267885951927355271,25602866469446082380400004,45360417099065370515506821,8416207410834000864052869,225897048922827795717493266548101] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [203292866699755902,0,1430732109297553211774,921384342977339555453,5301332287773718203170173,297439276647522320417150,291243346347368396959678078,73182420051265528693118,15984608807148244701097918078,0,973996873232780166961595265,44415272682625826623226753,139586031047683906934734488193,2083577658312695311612124496513,80829547190986585183038675280560769,14793806829733833138360570512002,1017283042457273464039149934969987,6819084274832057461484112796943748,335931682008478371788457348,1543307740710389695033806477313368688004,9830869991574431486789777484593530244,442519159741971109583569930001397876100,151874898168217916467310459514372946701589317253,14701085557344307185166517932699272967868614535,1255094016890341849210412106884,855749810394841666302673793,6199979285647678604161,6410691653605530803253210220102017,1623687282104700253746922626,2521978984675381805130186248913794,7673094149912054819702580646806403,1865737622327079066661218977412,21753075253227577799705988,559744409249571483791514568324,3919109901713231405948741366285699,555644827586763937527282931654556617391793734274,2842623350689573369168483762124558522680708,8604073894017788121654494441190523583515606963618948,13111052629709127757946082298497453894436486,21657817500006140481978336902,195006975547360897507518612612,1794447584292730208896,8566511876303964209865392513,14856791938659461487690882,10720254588645957596730802603395,2142667001557781184453510531,4813646512021459565795378307,24936405653993531756794512259,64741935278892739287156100,2002710760491633868677643928963,1527684392708971283451608720411362179,591695253971767000892142945668,3047741228468494333683986432493188,10180320383010339465616822822450267524,2337691843809308467136771720206522969934169476,2239943027598668339303452704378902562414758788084159268500843955589,69818577611830075445667920030741798618758,1078141429554614585505515141,33925872079079131997874905246172806,130829098186990493430647719301,2229067960553734786] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [29619833548252329279765909931321114227765516892702497296441639808,62431806234153287036041914982147389387485039636730083536290011102531399024646996328575,15325582541325020244191358992009301854268207492709967355519625775179823250589381063857321745224269694,79404325809749317247111460769349814919943042324332481472406782079,96740682906268964399531250000000000000000000066588934529,1036694174188831524791968722348776559594358618248917534405497684864,270554023099021445790380969854012182166716972206314976382758137697352284368378495103,3877372382955175950032143832300437652111105406988225644966054788790764582517137316299229424334702083966,6564701081160209395809163703231066632893065948290780762939399411695743,1451110243594034469067968750000000000000000000066588934529,36284296096609103367720038405474942517160510327742422794168890000256,24620416102010951717556285797140401077215048431620075399150037365120020213706038411391,384922083631748737126956796510905378356598125977650419206554271149977926960666627361347526730546118526,204317821126009865300300938056425383980137637596875256166539662181905367167,21766653653910517051394531250000000000000000000066588934529,1269950363381318617870209276054497328620123572294196959612512636208000,105207520161739519186200566758425091476516764635838702042040025724717626354158525610262233215,6094382842703802407965654798890376972893746971642769039986887946724891662597656249999999999973783922113145241470,7968395023914384747521443955266059487541140584800379262288506386640697458815,326499804808657755847792968750000000000000000000066588934529,44448262718346151625457380184947526885340865006059378717340918859662208,254418263942908391394200205019502201069435772962105366305141756685700403956088660263039,1980674423878732605041831959264495479926914576868490746618044795468449592590332031249999999999973783922113145241470,310767405932661005163862510083405507912828935128295945910400543481517071302783,4897497072129866338101269531250000000000000000000066588934529,1555689195142115306891008695134444283672386055042415651021439762423841664,18553231582408494896750607845259904454585016634660330201930578015427970326515955596737609855,123142307834507004700613756699215907978200861271886842587264254689216613769531249999999999973783922113111687038,6576699013858531377979671951340335538784690095611574387781094547166918566163742847,73462456081947995073440917968750000000000000000000066588934529,54449121829974035741185307050334515827331702385296909557150131667373097856,177291399468236806412298384612969655749492837537335274641348253058021415718418273318657836259180671,209208736022191467036925232949266779765374329193152846947611124051036313176155090332031249999999999973783922113145241470,472677224423577388861353994399803040514185739851790518398124557374346187231363199,1101936841229219926111223144531250000000000000000000066588934529,1905719264049091250941485765806110815248196916697078366900050975002017891200,116150333292647796648368402200910990347794237131813181952442515323062276649864350899097534591,147763235967441636634651156902635665184000669024619975521800572722229265531479793525844668598770819144077420300539229650996134495616894,13317815503063526040475405587116188836282211315400912847053721717907167136063307612287,16529052618438298891716394042968750000000000000000000066588934529,66700174241718193782952001936524697862728003416879548568300356878344531444608,13981177276787151907839252304560633753985214029810557304317645571690468916174572206449667608903807,1294262438039343401073756339495842665306958571677757018081775242820339349219171308229083891336026733934088787708257140606,4422452579379589449500268672423510715797101906755896665311021307655125310954733478317073793151,247935789276574483375986145019531250000000000000000000066588934529,2334506098460136782403320068711540160498767898918156839978102498201742126318464,298764197436494468456942333516008101232478791452467281144883409289652463572479616852073221420948144750719,337802496328268627680250404608409750024104539916476525655670992667913299684524673124897260823650314104814545786263531585406,10965433695048982760847662655404255228171218821324903526351199773349328320782988879371731071,3719036839148617250640993347167968750000000000000000000066588934529,81707713446104787384116202411436135764579890917427097879846717487465525290435456,53026460109092376547269571761989437865501074260278245182430109479148888154828233957809927911342207,9053845324700390424751352450031319202694054469201319560070291256088808466769188599772044472906482106435614516167786412307470653138067293960431894398,559237118447498120803256528929861109628816041224640926973586264595704222204280900853778907263,55785552587229258759620906066894531250000000000000000000066588934529,0,1099485873391897655676499528359938132053238974833812802433133118198569415505481053251409154841297271926310182938721273676931,10143566872509080002178074018773186635404152584822970153520948518367647611507950610962294485070491639697385503234101380484,88463324200235243439348166742221289466839168490470296499725685337214768625033656606943124816901801092,177010815080230315821834918412915115637797266996654332449888136975806205831124906780233678709249622246531,562427357434676103562080700330140925482970534208666462599383041011751842159936071017697584298480746777245022442803924665732,44001660856271695467500630380675804703485898902890722125555451381197041505627912129395140905534588036,37565687073924629924040598455963839218131965755980932306107059601814516129032258064516126481745028,265606792751791952554537197579371274533826714152915810214078591025856092436252194000903762720112710286938623870083,938971933732148595309086454376328796434975315776723022972698373124644850987040767360452198059245284905476149249412,4331186409091247411061524260561794684994695765579343235483723681105146540757951898027140,2205562663320598237492232501925223789846782507128136376306487528763891213617874550651504727690907384436589699,28456434013605506195220667671036944512874085923991658266279805105373484337029453833799506223640121955429170819728772,84925223707516210260297783200642470590713678763630241923734289747862505713531705459844,43814768419798372884879697359373146316550182396219265262726814516129032258064516126481745028,199209959568177764766487397158513630666214702049941598778672823259540320500278575992230783159712802337686659,2775466969326830302320039942714023140080153160897546773890112901550367863296653381621728703835440301770116,280688364737206165920757713658154768968404026870670224738590615993302864554046259299460,3197627799959816554349489212581721484212472805208129907610523774797589166131235086047290855656883331,652021136693984789557570875343605477904386784056402639854025587788713508154664592995254594968790336900,3349078953561021227252967461710611501599684685260704044352866345098800571120154189173458052,18910009452861347515003274217099243451808265347090851814516129032258064516126481745028,506130697671497283634304915544045496625720271276289372460094963045496230783159712802287355011,23175828527442636570306300827898761625838194286852083938647561964728982715177319455418308607903108,1178180628535076653432435814833568911599365120140435354051740168927737678520349983876,27698787413271161440373878266132561437834249850538124951402211186302223681287054787715,2663300663459867672036793443883051559312972700707588795771136874223538916674048658904385270941060,336067018614339219859816698199166083332459720071455898864408880384579520820284589188] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [68176269531249350171238399999997816042849152,103059014884589640007189141291836065071116809186541695,674076618590286980171847159094514925521733850485045153742815102,14283766988876267114182649844636492147621894586495,11184209644641302400000000000000066588934529,10737475110044182090472142995756920714784286147456,987820723754854042014101338774884340350004791478766234992767,13119554034571382400196678440995767028477407379426611458689345673265022,18093946198733700349446890199716070924326512946828977136894079,167763144669682512000000000000000066588934529,375811628851546946224706599946298445056820409238400,76062195608206106371999819191517170431840573100752538947518591,2007291767596708982459374244246376677771298927145853608123048506136493950,5536511451091836150518002657833460447096252629119,2516447170045552560000000000000000066588934529,13153407009804147129272002163784089115451073270875008,5856789061838229535469674601297653731816805656872707011134062719,8638579242885265420924520200365294049181209161119129071371263908532397375358,281147385642118867433206095566215351328897664710639743,37746707550684862800000000000000000066588934529,460369245343145177604370973892088623808210843302331264,450972757761588189644944763964775158609849606275969420873131327615,618546076186050315329183852148256400030675569906685300716872282503328221968826238,2441601549931560108433039989269532604534052838670463,566200613260280814000000000000000000066588934529,16112923587010081412711940373340620366657529233522525056,34724902347601158358219056670763876786445151708969133547085935902847,252600695676010624256018568113648391846918690910311600917048085291118494644535166,51273632548562867917689337649789236895465749117894783,8493009198904251570000000000000000000066588934529,563952325545352850820830607076744342566602757965063881600,2673817480768192444515346701414026470818007994365349614588578987475071,27018711153933141107965066034587526232523371565970186832888243005758281470675146866558,5083131164486671977082027486270100207493000038712408413667455,127395137983563970350000000000000000000066588934529,19738331394087349788360460105754810397966219359085853377408,205883946019171140984209051373236493960818734755555004611211746078851199,221952658682306319934399441366072427563936412336154223533268580295923623955218192564094,22611671953916245457257725965725187608122747313857986687,1910927069753460539250000000000000000000066588934529,690841598793057242660035825707899672785763535566931379848064,37048021126880779223825119890503217168143532265109360441671396754690413481394303,41949052490964691448551402365344555954787798649335018621402252272665210001469177154142078,4034157689871935902676488831679019317868441093170487085006975,28663906046301913008750000000000000000000066588934529,24179455957757003493573191953821857709500344749021850065142656,1220685915947545201271924353659754059820804620477889929268690869526424944767,9054583183966048577968267337903591654958418768393461022288094422212034218057396721392479272830,182672484658157590152093733375414925221892674218825864666253983871,429958590694528719731250000000000000000000066588934529,846280958521495122278365284762082603966502413243206280862204800,32671660801717358706155469620883711818918758089350079035438138576313687411490943,43397208197774020862493915368800085687722464485816464349413467558461754098229261637955483303806,6028191993719200524932233697215652483598523543565045658834193186943,6449378860417930918968750000000000000000000066588934529,0,123859584975593613386898597268347847101814516129032258064516126414636164,112670662029996334392810556390946024024132571058594354334234942329526881696802287355011,944583619164959205067845562808672648897535767882243119542215195460676171619780706731396,4489325511169704365382410160201851179616210274180563322465204561897534358660,17971130149582393249151038037876919348160874021876442148102320704026978004862083,103376600333366447331828573934550457852103505581988292760591077026504160524891658225028,48962762938813867635707850151214814502215628357460247334195751500827775888712107140,37031259193335949048950031583856920819814516129032258064516126448190596,544484412301063192454745440107715527855288560069547761390754235849827576265762354463875,248541748759287850576396531522872556701019673215432003291643125223906063069519054212,13895332084892511146308658283114824868822896985648319715839345513609005069248857220,4282051440602554245575004292275093321530477470298538413292611198090221548045443,7553719409718728048267952187431563945163088458426436540416841505824667178240527730052,6043365532934445284333334465646630991426154844514003216214576288870286066820,87777799568147487084948259241641558516129032258064516126448190596,9967383542177333670630657985893631367442888353226453392286868333486507139,31715225438116272542197963107022737322646558762694678730849104057599358367270276,1346359697965364194596638906905149614468990541123061084646899528164628857988,1809304647239699166104942863073082829193337395335369660504698049354105987,630679689718323402608958712646561119367360223352180821696441473928922432900,5220486015592126188302218764107100598364216512785247230234750506599556,5144976714253562319857041557812129032258064516126431413380,304926884941730588681670077763847233761567859282935506447597940202898563,1839469788549990403138978247364660744299702522350239087350755132804,147791912040019380850477934091797437034710833445050356280918548776068] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [17871999667287674058616042849152,3572870283914949712345924706567750647935,11573225798121226239999985001332606,1873134130433043257882025856707362943,290926955982028800000066588934529,446774193536438370301816042849152,10381535634548559282161510331863947880398975,858473682026271538041651199999985051664254,331927514911346767565330452352041086,2566085714833036034961193132620187516612542335,4363904371974144000000066588934529,11169999991682191851517816042849152,151955117038046220615348709058406168887423,7230846774233030655999999985001332606,3083288107282800490538562110461091380625535,65458565740830720000000066588934529,279249999958410959257597816042849152,7445768113041710359724003665713380943167615,180831653224765153279999999985001332606,2801126121225475440108705075975975579878391935,981878486918553600000000066588934529,4323786640099509379596287997816059626368,4739513607903497769638874276754598631849723134079,5497029909048280851046399999999985018109822,100572206320354040085293424185622738814468223,14728177307808768000000000066588934529,174531249998960273981439997816042849152,364942553610176030474876032992407723447227905179775,587498317129639498227659528212338350993151952209152671614,182897567339552492860805563130790023202567782527,220922659637283840000000000066588934529,4363281249994801369907199997816042849152,875987172730663576866679710185704764884872560767,466916066878673275044180688420010896715664811458430,109523132689048509642986655615589984350631198847,3313839894660019200000000000066588934529,109082031249974006849535999997816042849152,2163744403453608864646519819760000920924070419364020351,68776310531477540793780276689217754925829236842352811016062,28468135453228626558609914272345897111355519,49707598420404096000000000000066588934529,2727050781249870034247679999997816042849152,166608318827314629636209649534501340610118645573375721599,6808854734173327473602489821900664187599653540618360196530046,529028406995126528318575222187182804575017271423,745613976308580480000000000000066588934529,0,19007779702568369563017918295288388294595446190537275336787075,23048065268888504788199508114637967891514351785570385956285709782713732,82740046462247243554637617321962752629789498659455173087174165636,7222948573772985881751262625032258064516126431413380,6191931561574396118138664950572595573029189784255084871337477251,1132122156470790932903533581111092669963452538221095796639108,1339322329873739154967085193600807754368388,103614106637479026958026770386611682783373597775935669209252231706805637,361792760326593577155274401328774242621619424939045602737960169866371,132038276828870929754774966600691093587701724466530016855428,19657642021963626823073499105478468014540164,261079301177876986252158084518670002379569487809850676997817580221203845,14606669256928903166912980232258064516126464967812,571491242174237156087669113364394677544004284443973944444035,108342270828313130363600027511490548989487398866508809604,144619611943894597707061992952237753732,3726656802293226875720038656605291273698426460132888994583000221061,16377942361181388549865980465664248546691,49349551869910207924711421580723302680923439827813764,6886644980362093513697339956476872068,555699455599408639224866443622079896113609966550816198230640005,671730018073683999396607496633002310894086265276294,141168315446023733239713154990528318866131415431614866884744,23828678693891530713557058064516126464967812,57977137875850289999236493659319577183619,2237965465664060780988653923067939979724068776871300,204315903541310849672624138362085812831620,649299576457009848866049458582822335757983853319652412458372,234988910382684191576319011946775894008140648081897729863836735014020,768533770012081416548234164867741059436218247] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [1878866047725515273438200704,2593847845637899542893658495,1192960484232396785001332862,34828474417936269500907646,593279914457371233692099444862,2446096103823705104120826499858558,446825803136701554156391027081086,6524253094236161161651804334213797412734,615245036590003308191819733795962751,1281694692648002763379971206867841220736,131543294928016751740804979612746113,383112659337216066588934529,88755802709451933807090562531713,2037140325064912318100054245761,45764894860276313322849152,138316614791874720925286039679,29617550913961983985001332606,71509915979828755576229107957887,5746700208046080066588934529,1143805338301457411306849152,18117684827585823886567685740593279,740686384969809919985001332606,2359827918802445948465590995091583,86200554710630400066588934529,28593548291506960248042849152,236753736903943815800662473587485278335,2990357663232072089599985018109822,117546240774242301837500907646,266938624014140934404530765811121641389950,123218004901647802498014968826499858303,1293008578609152000066588934529,714830781457534809976042849152,72017592648819322374345051471142486143,462774193864245247999985001332606,683097351303864106451430670957378240639,19395129968885760000066588934529,0,177787474299677055847392039357678979,140012383153217544319638698661138196899071364,2405514912929454884939992320163546500,3467742833370984340508473165499133069526172861828,7152220942422717023911125265895422311550643039942116740,57117028813734326086607134523257490337270478324231765889550059202620654724,178874872833308903741571027900450572166,2910524293398934546022400393040005255,2347197735324738348386748260996069117226952730183816,354375509242709099024516126431413380,15110818119484418699546866261329283,68069719136510265358891700356740,1686164183805416331587222603140,136040189562536877003066304784205444,24326229956598175511695180214427728381316,2483277719675324133039417317867220205020240971140,3213059197272535306361696605502650479107540944260,37743869962894253273477246464571346636605135717422821494817717459998885905540,232178745376069080339139992625031856930457479,1197679499068983514862847455483971012487,40519819254923783156919627357922822023,74367939854856903017659336067,1979123847876277063562391388248009735439748,67128959523138497683205612733828,5374195587271552555820368835155166852,295474790275695632119420762831068694148,20543910365988511817238712716879094196277459846532,1033566427460501848171014830079337574673824868697476,6993006261549905841940667278032559264866075116932,5221564310120208913358657911964102129655355593971518950631343519073669,9640623694098102707241710262234777034975586060167,4367795426637791151457804469461966030727,64767747686124775304099336062854,401279918383248179593023228039,5335267690792555910516464878931511432,1442010567938180126381081732] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [43747490133413430144,2923890031077932302719,76353313859159401332862,10319217037344956907646,37969235658957072835444862,57052318724844878821025022078,22409662941202228336230269,38693022975559510874698907261,597542374533321361862791626366,385829604854806718622378827112939390,2321275307526554164658176521922576254,85291247000000462814713988474110078,3528312674627828121610066336092946302,714928323860132377272432902912704383,2517128715961575489929224656557080961,4718519035217807356723270967787647,378497375088523699263891503898132607,168476333440519223991120626289246336,943742414093399272159705203072,16308818799849636233023226240,8862460410815632854072529592222080,14647667775654477177296540303745,113506913353794588934529,61371734205157896410595712,1381998980303551554474115713,4513596637124315363416480121730,2077399715587791895402157081475,1734646227646141589324416,71986747046933888466387585,27921455107120832887999187682179,319610448169520988291281945475,38844387369384392426368,1371910234387901201491656831,76888650291707787683790718,82262552148507138443021090943,1702686244208706588934529,73182418408955934049152,112741427677188687462039679,213737535616292331002368589694,65665440250302204390567936127,25540706382643266588934529,0,8759845161575643309683344771,2031909662915877145715902084,180408710939711785008203140,28544003075501548589249889924,15002257308849694470729447465319368068,867615889107181906292476777349429692036,417964307468708554644562372956729346769801282948,13724927394804060366128982237781847710576470164868,735248379883094170513520923637831626305865349,2915892728823644509548989055997812849573598955398,2961222507075805502298890849274476762608264508691624200328,401183731643146306803049610869634325055623,99465696875190787210114640287737139464841,51284031725933356879021634759926294482059,105349658393359146972540308154743592819725547421928845,8402720122076566100055291205872224135,5541788782869437273230466494269319,714292714780713573312980855260806,26848511922856922696091272579,253957844034049877586913756804,1015719024356577015899843822980,90654436926842772138666198660,29824002420152371906835809924,4815795613434457746134638061192836,262042259319308192013339952758818180,1186258966219534719867138235198043861714308,4802330283702339605652801722171754117,23779224111001110429834860820035447130306480263,340079216195608509683541072949608978328029833,1163199375277334993280536704666798612839292368308828024462609291,3189551387750275949137349463738246,26090798078554936377826839130397706631,31904684382143967082017730310966287173768,3670972232370577559340782176567888152202122,99680991984118440379429417411589492453453303437,27346405551532688896282969239488940158101000336,1261921284073929066740393732946380771532834695,1454316958887036585617432485660551,31619532149099208524228233095,15151166042324550555057555078,31756157982347527300] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [4098814730909614976,38807476869790636933247,1816381125824187837153150,9710824533314391826137215,7566026971612188934529,0,16333947084429689324674,136721074542500158541955970,237522084747030168896387,277430513399072387,151931483932467707151234,1218235510801618980365959810,343439559351485957764,1826840610511449799952003,683230365345448331698852253533545462858370,30990595129196861116360328579,466991187629033575826263642850033087841155,2397986677341285016765299197572,2651572243498030952209601364395396,714879933462607839610217334404,0,544291017700756888083377184552749191,47877413598571995785518284992391365888649,8770025589715986693703781388029067,61232769133417708432574376563115049977337076158093,697232908449219379591474057194443307782287,790919126944769938155787103539723701017346009902801719697,22389841849780248738231650438,4648599530259179867873663003167111,17866871475307846663073479952776,1524407379894767839033156652257613015389997705,142793123276005433339507967900769051984185758499911431057148554,447721460808991576092132087781624714,9396620845976545761738951081230372236,1084958207315880738875005570701,166589472861447899397147867835103678606,0,21747602782960476672212148470466224561150333586,13182093659203996784666630892795412122250,1544257540215129875545294726,21963888480402186177253388019402888,36180959957962655898371974,1094187652552323271571376670599,2496247456447170438,365780936980533024081282951] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [153332282416071552,2086880529927471231,121475207859898843006,55352402693865983017087,504181681095708934529,0,574666954967713154,111912160594908840834,116756770402035533316738,1054016538814533764483,44038953047980934274,76248457533605047075457,1591137454905502067753345,62385432999195333264259,277429701650253444,84509321313994547757483395,10620173104110252435779519362,2392082703549123682183617536230018,1417241660738435228534403,17646439283368053844100433160800732035,2028045552157979666848908932,90785519508614762915243984516,0,7786302474493366981416350929684358,112016675129395402063809412827527,0,3188568304914975297817437681191818,231980828353167181861950362685156986252,8750799743955985151381025394429838,1316885272616068501653224106502816165604146350428304,71116842588222745993371945094,298323813872060922704412410904938631,4988841312537200780935752333953416,333995740242312908923170790677383817,47786779608682262339785713284181471497355,3684827256095238430105413456410827706175117,7423860395920521477702144666474617753604496,157752404504754985921867936871534916705225875493779,82172855811790634694067065352194697,42905992280032353459208639057035,2775972172458090259831426444,13746846640101846712455757250871159000461,354370148686883693769907341191,43480874063355934049925,1748071581687265672464005,0,27108451649461651077,195007454144876266161798] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [547796126424984640494507724056129324737465564475389346945,227543697610049651597333607515368928156146321767177758015614055662813802932661779621309546880,204956444133106286429507475175922321446802238455817732738,19172864424874462419349549371880905273162258959200197772417,94395301224181451883446387622458068359657354687750236584416493890289396985886434203221532255224192,17957093414700749486024430014254652195772527911163160580817859650421377,127395137983563970350000000000000000000066588935043,60073299765394046148464372847369204982517355056628549817006476232983681,2910269046563222270450421419915184517592781146812890109242770951656092182026382599576584241326895169920,149413247773034648026971925644363038719837942749086374724226,4625644081935341553431756709627756320232250851805914277977606282818061441,181365336553370579882530645140984801401910162501610135055314907089763635147058823529411764705957759779200,1884623607803812074696356777744041474874713356483445914583298515377033282177,28663906046301913008750000000000000000000066588935043,471572029461381996186608562917635241957427000890989326834593381981056017461257422734465,7617397581894785748845029707360520178130896878486772840077477805362681548792647058823529411764705957776556416,108922257626542271794471272870271024203956508249659196026684034,82525105155741849332656498510586168386926294731334581537842153673867392122236673424852097,390678077987695178451758577778903555660877076401149150824704718619062030691411580937827754805351051126337864064,8972692996753949577588079605993284190700233165251671448556066051229660125823617,6449378860417930918968750000000000000000000066588935043,14441893402254823633214887239352579475022737565011431914514895075717071744855664585439675521,22280266662687902091055086502557857709297476777201828956433857020915966180984849857190002352668371487525082888307072,79404325809749317222177065787545536531837061000834624254323753602,2527331345394594135812605266886701408180153525786195746057854265530019502213989659969543439489,937686026445114098201898667958967705270542496383772960082225180169778891718415510466099225804741892077893810709037440,1199797343851997844760520398992715248217185338338216145833333333334343134315094508161,1451110243594034469067968750000000000000000000066588935043,1560846470722932649573374430605394975261342835040508401621431779943830347052698548882712029825303681,72399737851050734342447485744671644816162115572095388206146187386272352607727352946820428980029928841212602693167638348160,57885753515307252342771689096195250882568591555041921256636375401090,338703684146876384957422251441370709631732934017180147453700200232234892703622970110215364483525870721,2493781585515825681711577881237813139216894236875321706069942607313839953360637002863565632964992006398006200375481021530496,6748860059167487879469381673969413289645065863927205403645833333333334343134422468690561,326499804808657755847792968750000000000000000000066588935043,5038481722869541696771550155820511572225482599768854147258417514643305930710087063406134344146688902273,1533675675092232794252620396961255107224686721114421122847023762388840272204636229595613899468138272262318254215391190963224960,42198714312658986964992734610229376828212112544545672491758714548945538,1022811789742516964444624681631563849161773441835110751462993282549250438961259215134682130913894852691073,7312171961848195267897216992717234551771215726982449512382600915796224192646851129446157051288409327371350414005539125033870655872,37962337832817119323695432888427111114045449843009312947591145833333333334343201531332690561,73462456081947995073440917968750000000000000000000066588935043,207630793317730943782258810371207461379840012011101716063974378047034454454325401461183130587295478729376897,4716350915392085947793704960302616286256076526109455926633921681577689404850469618203732725533968505336968067802238182372568796070272,30762862733928401498055789564844561861487018398348324310042914267387429506,42149051043499381587798538505355114660107522461483667995605705935374750561644384962142074115301815952089515137,23531436738028118819917308232371907918720523334003860679479352551063176658463974229932704660981698885830965909090909090909091005944201600,197034819753764029064616682859947545136119211140176845911000622668044522780968632761413006321943169,16529052618438298891716394042968750000000000000000000066588935043,8556257361830374462323103316587088276001827059843794740550290655223861658165724446573494335648832884668947989633,117402690185993041120987217695916293534185123511863989443334134547730878296329485495859689039596629310474443747124181984862525288625246536064,22426126933033804692129333561524660635475387869019265276168901697996933333634,1736920244451566015851589973267178920028370893149428603293805329462843427666705462749229923168411023722564471194753,82768896581125093990295988475620986941602402946300003300005499087075141810190271603446679110055650215860603138614836553288538688560733959455104,1491356550716239935990898080618784685314909073620021646368261673098858205427080288178156754669652574849,3719036839148617250640993347167968750000000000000000000066588935043,0,112143041285241732051913148982509760658565555546473076036650492350260416666666666666666666661807031685,78827370622022798530318968322932189026954863698762405236928331963852079992050853917821249999999965171528679744319489412,12329952742257246981176852515841702066767093776716702189690056222544927119263383673075990916224877700,94146747074947421056373935179701745762244578449726938065592447916666666666666666666661790254469,1212262523983434041219822657792113633632520826722387497986523894957310296132050398649999999965171528679744319489412,60512296900870221441826311520657116102141455762885196410157436738168184002369666156928795780,14482466952709358470015487462157713869919067617594431803385416666666666666666666661790254469,16774177724594019091578058967837335597250110870309428750185727434170197435848993999999965171528679744319489412,66056140884274492135168714278179012466924612961954315446570374359197203402678274407003288863876,167886355732661664691762551876002611535067689095833912760416666666666666666666661807031685,2880182303166977664822929714479204362512068324714226474004914173204898525062106639999965171528679744353043844,65893957401907120044174704830685957397565170864964261405166914868529214882948,2176775180888308469087296543875709154610770036197916666666666666666666661773477253,44125515695944619198056713201689185167745919493146483942133405076664918399965171528679744302712196,564754011986831001837230750850879051066612497733363096894158485059007681751254148,34550466319102749056530441068760954919694351760416666666666666666666661790254469,67829323382873103816478642340066843615771406431855301469450196174066303965171528679744319489412,8355201676832377420080397939142186576722287647166585445424266611941341155081421956,13870673319211620258525233747589099547738545416666666666666666666661790254469,39901217656693313144857606357107716434417863552229389408064482995850205171528679744336266628,498102039369931154453461052034724526649133112634738015854462640012551881860,25184879855765701716098298776766801002814816666666666666666666661807031685,13831494769084932842282625470440088395480884295714525319760452786523670782137250252164,39392807786447258395302400858749257169795260922522509692937310531795990709380] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [4631635567432787908224285368092165249,4269820995316351888247608994907547355856299721088,79058669330932344421615874657575548387969,4363904371974144000000066588935043,162107244881220957776462805449117500545,3484143914117847730966391719222114081713055838339456,1365514787334330180185927319695294497410,5673753570990247189096487646016294847617,49355915203141452705647994442287591468022223759701701198208,43974532849864000366599369271496493402654540417,981878486918553600000000066588935043,198581374985691247286819093529986536277121,11401216413440568079006678217568608966857303672006260199948672,995460280551721681111689928183207013155458,6950348124506421824717762454717778226283649,21343204162105337476198323211209924603544399272286374690827239808,26877427576334953057295889840735236124869249,220922659637283840000000000066588935043,243262184357775361052875345183032320056329345,5399830653730666613286170083365319604978012518629313511362864578944,725690544569589698890670019529187049678865026,8514176452522491817164912696281234112866649217,10985124351512486608216005698521931966145833333333333333333387284087168,3614263378756205151649996124419343618243914203777,49707598420404096000000000000066588935043,297996175838289692862971873673968646662538888321,3020909196629715783525362119468053181966145833333333333333333387284087168,529028406995069042553478537249352796133864538754,10429866154340156605039415083717780534510244562049,6636082297581772062448771095980227745143007525836729889095222651643447050624,14283766988876326910383822006291757820135642268289,11184209644641302400000000000000066588935043,365045315401905602660227324466024463749444184278145,1970916442355795429703456566603564271519134631401040980697268874046721812693376,385661708699716222338522441188796800248756775977602,12776586039066696943494890932062171246253981762290817,4649619782536265524180132339868567192967602496312587951045755710647194664513208704,4286230840407191701287440245307365651694199656361067137,2516447170045552560000000000000000066588935043,447180511367334398975029724652435198723785744808379521,1483228710629068702220375355442837021537691608444758828364364285891002303390019387776,281147385642118308200462823216888374944061235193479810,15651317897856704005795000157047046391066508086131000449,55465170386520251404760546334798399471755933393526575623622570832635080415650316693154005376,183930072485761064335195243750530996008962262868284010361810158209,566200613260280814000000000000000000066588935043,0,2790568405070991879900088500327549826592666666666666666666661807031685,226712366521085951946149277341529971663002663345261103876796634673470623457904004,12912385281889020962944895075515911506124798209088166641661741837157508,14013408580568472445827826026454494106666666666666666661790254469,68608607069456069523272230939536963923375607080555188372835438432656721284,231318214690861439261740926394749936162564524999351436715346723972,1292788304072246387690447418383288148266666666666666661823808901,2744331241041071365303248563323189489196177278288814747366908943218935172,21112060238746763863560634890575883267581831395497716469783954564,18694626910835344322735922929368540970666666666666661874140549,37673575744070427248368985833302168133903419928228474364911389797352836,65449310126552314990782509423594078473214330244,10937389236401183409971158740177466167834865540403183188723696513588025795921151365,2500689873274931535947040426666666666661739923077,409241517180172108094436057961356315669609678470,23908834810599195810682333749789011484951218542184068,895550282389342189359886053062302791782430246276,153123639078513775601617341287080789694767505474885468591588997,159206551511371919520639450519048631749801646827322522961799,9094255937337157957344469319131515745657259654,15561337414424507688209066666666661723145861,970388278745772439025181047540813036248991366,68913033111831597385704860458097051157467951957636,6722865813827745802316591130107544964,10030344128593863471930377225098619329346542549250901637,90202632453871028187040248220318906081279999999637327087495,281438276098625088902652126414445315974,340042265874850195966617140787251847144949363607174,7684611068851011963562666666661723145861,10423639855496664747990961271202744198,6217610650224442400913716030822724397008774,5649770521159879836014604201675559309055766269810876089550307710109575] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [2515697667116050682256524417,3818266235432084612960943712993664,34828475599040593589863040,91704991799473066169685559082123648,3787896340555366352799000940478848,14545221932375885427526577783169,383112659337216066588935043,88184841387429076815516501121,18019196100995705040264212391428480,3524630650388105790182173999746,257855955733717955487325718021249,981780997428959536720364956736505020800,1706734703633854841252646978176,11012767507278216913442133559065346433,86200554710630400066588935043,108026483361115217693228679791745,253566602243966645651317906285746855575936,2569456844904190194499880327873154,3780926979077461157537273230886017,477302834548493292271940146886318087889108894080,51978085642203230814664425556624704129,19395129968885760000066588935043,132332444697780140281456785088545921,26601649757558153562688246373841424616044134784,1873134129097626798741912686866760322,0,156178354547546898162905896098807506526547005245060,15244593678551966315718052614866308,641942024207212805088757406295883194309589250901637,160219479865952993596825789969691601766535,35933077899159090304459544357105607666050545758696854604188041,386060735386109302926872977367730054,1928679545825728160324444437690162811602822,316727573838334970685721490457621418882227834816647,1827697337821233987916636600331182172908109199225227657,104027823291449886747306666661739923077,428799080734594642997594612819920774,237221972996350712088233239410823427524757382,312566542587742782220649296427167057030270764331476734510991239,433045308300201287860042506590404806608516,34568239234225003717937749656964,317494324560699784825072012032221834020484,11075012844816376546804873736025209745526334669302855337092,130791411988467989713398143777197230215,1181648040439889389138845455832227909295100937079433,18874533917276715072372383313667072215633661067,8265752431067860517201562627848729680465677581869613609682111885,9324944846279016826003880249222,850056836103650024226807711878,395970765923043028507635266908912764087273607,402721821665561780913454893704529023361845641,99747261497916728723461823619139089541261396617,1965660124565936849958286670584038525835,2206720128372524100266661723145861,458113847384127431663976328562566,56670455417312162735133395078,5371362929540290859295089997708979815773003013401931581319,96479127954698485746154663083875334654601,39475033223817354075967903347638002025452768139,6147649823842749488691805142943364,68262303684217563714785338557828,34329989414870849561273260865887700612,1086220444456441401372833834929186878438213387652,416567519802652081927919186792335288731012,35873221098929511612578031920832389390859102658803041668,369306250797709044126813260475181654213407291524841301970193712645252,1357490830679321700853484293845657290887,3601285340829038735247061284701847461137033,618446472383675246085160376752248660773080203,20557983113596078243734754371450274370979303817314798989,13882236689469901286660135552902,3778030253510420104575289478,2203579309129866330305918708875507566727,10819722986733658041128689882716214834778966409,1531414721037042270429875528995271117449,6133069224655223618695350340879327651138443,46862558055017130661706368645,1250607613278926820683646854,251868647686119974389254278,26605184618526383234665241618191937004726617991,85773655403612179370787797459684819438217,1089130905188657456756935539528675610647469591435] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [2843359167911680967809,1143892251306471090840437120,6631958679705869485376130,70997186241422285767809,3441129630143508593084056437120,179067976025029183858311808,31811562351969528272417607287168,17951307292563882793484999161446784,14644668059772678837095141437511860608,3085651900021123857458893521387903,16425351911131470406637639008127,70376943271292544979700497185407361,1702686244208706588935043,71986748296036890699859073,222501333986578296693800010112,4834865652427229877296726658,0,3420173533969833250171350582916,247155244557777544237145672222084,3058024328997375623569487398532,4677956378208742474439927101949572,259403755799629567327522703255176580,101429473074229629176504937204582020,133190670274673343213081085849556468490391764659697946955859985540,3990919065885527715976731801233360774,1644065622559845733337041994801708369798,191744431935680514478230248312205782356367955533117656751455700614,61615970653014278004066949102167296135,7738126912327046366452158888470153865,1012345273558950807645036964102385954841210096523,2198544544312149200076437142538375,24384605653293099296637264041982855817,1482675968800972565151898321614190972043,98837980524615924992867444104988249721771060130909581,1187199286233808271912830854,16751121605828363149215878,12802079929901076308164437929592967,25564777986743262343311129118010214793,3779843119402522826520356249176713,239406186796418105647215873263537458059,1433599398816421689591429,56645489124905448474502,1116740877366524580563078,82305498691843481435921245763720907556743,59240545975287647200626560240009,809506979201778796445730436,34096098019664561796,44032018166706710633416324,1109387928278904126168008324,480138249287237325725767463860471172,138938302924404032708285030197268743812,13569277579057941874874851485888267343141345960300741764,181655630317614051158222191372568454,354793853533618174322241926498438,41589810381744811488354792656659676577392088852860274567,258535304150972120396019341987665875995273,5940931900825756759432369275708920148823179,3362863609266317364141235970042313965835166981262733,228204517299044437717967891040390,79132061179053497336591386758,122649499251151991730949883367982045335815814,327461376037921935832033717320564666947489067600265,63183109819515697700871092800137,21167091087540261193973351425647246827883403,1865737621142470104298733996167,649723469616853130556215495048,59044199634702770582302278819231598985,3427928526162370742244052732039,2900946021378888699490896265,3774389108769713915782,3296378926840123643496326,283288263232619516412562665539719,23628815659384051768959863176,22638977309396173333505526083937864073] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [4514690646006727809,38596376370600898429312,9094495726193520968322,40627837141860451457,58226838631864477123200,19897923189695251186304,1449957233559892756955776,2523425892042307645930176895,3715138265120838270698225535,1071933614691851717423292121472,2518846720333483424910818902399,5757267364770592849919985034887038,7836415359767718851153920126,16846430376261304993888002473855,72545530274131568230400066622488961,1837515614145037351232682802184577,298870052487787255326821887214210,7566026971612188935043,159557068516947156424557443,0,2293735952652089591429,2496247456447170438,3477204781508803528582,23710152820029375415154985240455,202408795828713195139,1188031166669816351458178,26129539023739637324874627,22050404338701010564,70451928063513666422403,703046760410460024288913247142787,74514132275205751112435332,3919861777285437116343551364,91567021278471817228124915332,354382744821479316710487338047314596374742405,14615377708809971070092598820898951,336672302038704419189721736,13498523036629553096119321926663073664502153,472367111513901577229986874092658461579,3556980246878864040626053,13585947979360165761817292348544353669,1450581042552479313660038,20493632135786579512505900135227446298503,22399999929713144169198946952,26141175642421435330636365793823369,336207718383566436226663413243677578,111090076091033516506908570024456468335755,3895811629217707815818948141798814960231900678411906177338765,296364086086187896117922674811662077067,30362908755911785561738312781196,100623317617504090941802613947207565,631678364012231581491491325794932207141556367,15486982224346253728744154495117991121809,1413652424542334310633300232012006322889725332,194609528644665285244068178968443909422162262519945625,244959851416647135356724640842662546998692284476088665740950,3554972139029815969410971651603624513344145,1312371129046934181623630894104829965554026428936524948,129504690656378796193940648357037959,11941415605135252621190,1226021895367762856114292614,11267784682358178666004408638473862,5929170190846035854982] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [453737558672513,384456627371278719,2131065796259053439,12440225236459487874,4758846329760023681,4514701297525621376,45085076187863286399,28654509558140600447,21681480374076373106720896,2318903407025970119296,71206902851159401333119,1846344125775857001332862,8775749568835850743283838,58706198810421846635301732478,1570354548544824935708721021,339111876152579471209234045,4175242657906053734899744638,3728236176033987996196234135966220415,1084036294789038081784575852672,1874455583287519013966819516120958,2010528113634089417998897734910078,1984646926538614139466001403707263,72268911847407617784575852929,35153740439141167923270934233215,55887886833655750530341621891199,4817892562121524984575852929,1702686244208706588934529,2152624511578406341675549056,72163535904969214381192718287489,1635939519683182462712609407618,923373270525239206883918464,36330730757558585488736896,2859515446636620941857891975552,55537839229025862542912366215808,2803435676060203049719091144327552,24537895897560242593497541191997292927,1976044060123033994066177166507903,354729955932988387185764356751745,382348247434289808412935043,1070078539882210893970226185091,26103843200438585488737154,69317286362087206341992492794755,16063825544329344829391489,134950238023023581724478945002113,35921261633860221712630659,33568088720412935043,122348762525720773952386,37285716894120392426626,3192021323958067723928193,1176103087509620048691233410,174460939089033562127762564,0,25376422795082368389,62014113680950659,179130883931014274,2964295949935084417,462069405107454849,19269402652900615303092142978,1125418716951062532752259,504181681095708935300,2399432377374364304516,2963920329275245956,5460590084040140556166,148603505780124125063,3435252299171460,293396197141289141635,904534601720536018158723,8429118563643992147332,30135765385853295841123796613,55127754600748561482002953504390,46871078078182490080900,3607101491556484740,1846344134067849712010885,0,58181932414170270754113670,5177434165443939762759422863254974138247,955856154014873630592322472329,40205122639355934050182,1351684687863265672464519,86026076734814347757959,135902944506148815525581588616,1307909498692520774715937426057,0,4443160203386520965] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [4278990961067442758549508841832478841145833333333333333333387267310978,15172324236798989780319396981858240353245250130945803395,745613976308580480000000000000066588935300,962772966240174620800334209998448689778645833333333333333333387267310978,773788536077116781882730928926819460556524594337088570499,11184209644641302400000000000000066588935300,1868837581279003492159803334606686929763536750452801964745460982953091630466,39463215339939217028488785983752628931580040931295736923267,167763144669682512000000000000000066588935300,3607203228484422306358325322022193923369230784677256659096253281729008578233730,2012623982337006508044909731515626295044935960417758045832323,2516447170045552560000000000000000066588935300,941480042634434221959692857885985519894841529662119680188667288422237661167519106,3226843376943157649644524241885667075449963117653274734648460419,37746707550684862800000000000000000066588935300,1942344229431762362451254228497866383347804360458383234829962797941462239665502258562,183930072485761067052193499358406373919718246398006731004829074563,566200613260280814000000000000000000066588935300,541914040011461699123901137432526706913603057878184836671359453059023322965583483340162,285033228804773616036538116665443746572407829522543577978352366683267,8493009198904251570000000000000000000066588935300,702484989751058504229582862698777552473800559144495128542855243689161943205895966300795078018,17957093414700749519148630139751535760798421127098575917596664039900291,127395137983563970350000000000000000000066588935300,255002051279634237035338583082266556966055604435577665540424710912794202711635809960780700353922,1131296885126147465592145003390746927191771816217955223413598693289002115,1910927069753460539250000000000000000000066588935300,725845110355438398188240454876776348168700038211687913618158974410147058823529411764705957726225794,71271703762947295495906542609931460072572521411156822827762742806547432579,28663906046301913008750000000000000000000066588935300,279450367486843783302472575163085261683607334666066581181310069246542647058823529411764705957726225794,130039028938463036313218769466472971931308756875790096697087621111777445250179,429958590694528719731250000000000000000000066588935300,840836516082672365397303277692187251346777648950206780337481721514740755178542683724583225914429245916546,8972692996753949577759311850653893042288733757897118643839382866009498873201795,6449378860417930918968750000000000000000000066588935300,342220432776779348492820720671459208487439963254199058622336332743792426904479261824497166087503455095784834,619115816776022522524778503116865553435576508564656031774945168969739549503358083,96740682906268964399531250000000000000000000066588935300,1085307441557149976529147212815483526564209286386057620247164279435226841517550742181617250086291366805282981250,42718991357545554092375594379763902657960818314165627635521854936860220301318521987,1451110243594034469067968750000000000000000000066588935300,465596892428017339931004154297842800424925281739097744002150138203752032473889796254378443229168289034292482508162,89984800788899838384004089183084336885561545689900716145833333333333333334246210438275,21766653653910517051394531250000000000000000000066588935300,1552231893603741424496435027543713617606332655373932874315375618803037797566676226248643405410903126424427756474631554,6748860059167487879470378094500423079201330741246541341145833333333333333334246210438275,326499804808657755847792968750000000000000000000066588935300,700056584015287382447892197422214846107436677722960623524574405762381081428584570726845388852706155179370765908203308418,13852021988221886191016985272220104324579649359554462022359412377287054696681916711249478787,4897497072129866338101269531250000000000000000000066588935300,2447639410481211824396446323754043916737909576959718180114448199479193780455338827483616870044145906271706595175292858631554,1122013781045972781484743276398384661086336943614651558273281324692888523929998443501685933187,73462456081947995073440917968750000000000000000000066588935300,1482698505586718484685275957551741699084370965377598216786638891512100630626026733851979375200577020524213790830214184768338494850,90883116264723795300598127060680175239468696761036759850614348197705171962796482342510759085187,1101936841229219926111223144531250000000000000000000066588935300,6411317382893369848263599503530904248275574506815855446718886284088600257814829530140739557748690518465909090909090909091005927425410,7361532417442627419357464177070191672066800354506727105922683348248811370147113499344806133728387,16529052618438298891716394042968750000000000000000000066588935300,3750620661110565103989497240199571658953126812020808128400821847535888189775802852991419262663388338955965909090909090909091005927425410,17142029318577470528628682050749120296491268416489761510896068797726528577779700895389104371334546563,247935789276574483375986145019531250000000000000000000066588935300,0,21642280083670323924944326767144533154848969768977018716595054083823495549125764,655826669202131028028615962640743309467310502374813680774245506555773502719108,26011231876563725919551473385773106320711838404932036778397671735846941929604228,736111700003593342914495104700060348109782311172843360249551457330183868162497766552842110084,10541993155532516476242654028572753059262920903498470690642688061142803663543620174980,217043339502826393230479662648735296429837538187327370164544305799982820842975382307972,11243525067881016165768426074304018828795329412184557100863838997964752004,288295514561051696558164771134783931906728656604702179908848254770578564,10492035912597873391362367882622464504169252735110767105845208295769220,45257945514386734278494192730605360295871387727067226362424498682168452,1307451732816085290115657409725492101517544665439887586380678516802692,124617621353236010001923013114626758826842181445939460754024531076,4535294438653566837296071874096144975997477791303516625978885252,559439535080482365776263671094535205162398758600856219780228,323420307661271646569219913950084665779313010657604627628917892,171652201282416396438171208667997490454023433426142476840755889284,10941578363510995472835398086506664860360316005992465540,36551044017459319210458279360801411409378591198461133956,2333207153604375528327162532859777580951624185048870257796,10902073486900009150488667808074814220706189847373193249924,95262557816887775088535177086930078444051383439515589903492] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [1003671956888048882348582491914667394,95165061230036829802060302288003,86200554710630400066588935300,643978941856732682593426285746838799746,77874329426027238355627219137954947,1293008578609152000066588935300,47781860298346801003701394285746838799746,2569852943724121408000832957703357571,19395129968885760000066588935300,34100617196413273765276829967563481453987202,84805147942213454428944037767075431555,290926955982028800000066588935300,2898552461808213083336792922632578595761456514,2798569890885535923769235366280205534339,4363904371974144000000066588935300,2278734262970757489821508224098803363021425575298,3083288107483033143848483296269327212643459,65458565740830720000000066588935300,163158536063696052820008144332438683257416911640167810,120248236233807505600705736480233384072086659,981878486918553600000000066588935300,196203479122637543513896075921406051020469942371519989122,126050675472195531662855314285714286068944569475,14728177307808768000000000066588935300,28841911431027904580242756185038020175779821006514421400962,5672280396468000109205869714285714286068944569475,220922659637283840000000000066588935300,11425736105348772476685727895532775010333175127052509692706915714,255252617844348022679924845714285714286068944569475,3313839894660019200000000000066588935300,2365127373807195927884024159634424298905853135900413868155444364674,11486367803044981287081528685714285714286068944569475,49707598420404096000000000000066588935300,0,6817584742122231460364161382843047061356570930351949788523864726275204,15312442554875887222140096239339228990808360324,92037926212197047528076242152710734106455403758724,464013410753814504282890595061601540805592452,13438645511538165940202673560750814602036356,165295554709798025652351305228896136430980,369009964982499928134196919110353677884916594917868676,35321918179441751728330176056100228,574594934465048018597570858216163739012,2345193492776098931427942399999999362247853444,8557890164326852436825678533320769057833584110036114284288981334459781,2354794545268341989443384882857348,27361663545177652240254752678519866756,791972812624506956709242967611301528964,35380711123411532026870005828660542885126431773753112550227705234821,156986303008631201814454491776388,6425969641621902789007936305348565411136900,13864691372607429400935600623114506012296580,3743636403967534910912545253490549344236738948479707869644165,312060530916542369790935338743596420,86501960585388491761275120851715460,2306266489688392638799142486936749700,1785574270272916174449168066571199667235060642305044195476869,169710004148060021950973387289322083123199997300848100741,155361093671095505228217096177028,843129168216507656617862518319549089156,12591237995421294420619577228827657860,41433756230923464714224197504702486444648700277833770656499077,9953297159385569513184624639997300680328837,260393429550542987822948931440397812364851723693222823558,11099988577650147166384248353555844,362415991850757777494706266613314505246084,13366305878397325252037038933636,637592945749092320674029430627034241394205905880453,1856723605109039865724927997300663551621,24952742381971718397234657627893001794773168027346806182807174,3100963867401188454298649988,43156208772293043025560569476,891087053564380481269824325252,14090382999749986201130868931338510159473560797476914565,192865514421287796896551704985597300730660485,7892165650661791311959427194851806066453997493728481412742,1375998261888923376025599448147199621,14970718263093640817635579543420463147091147130502] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [984509781335120582180898178,1989849180065969388122375299,1702686244208706588935300,492313692411923952643799876994,184292086788846417457939587,25540706382643266588935300,27077343562097463484831341315458,3870142759563110694128944259,383112659337216066588935300,15441104965309705180968008586528130,3524630994007939035235004744835,5746700208046080066588935300,0,22746572092763541424515941764,2877080012017972824204478084,59405801905811631280752789124,160828307756497281889384732823531631057944519301760389,849605463719527755429636997117300730660485,2014778202256718909144025632088953276534676559447230086,61565462900915998585187205119448231085701,1573613168579268844300486356209838010792734393990,93458178037153956211768611145092,27011632308893325540674602628,705432251116135747330318108292,73519226976571512214393121794511559740103034245,86200555469799421300629997445,2443748187675054592628177063588710531469575814,269554362274412897167131839917422053511,16426585343814696661989713136838056249668176265,1621981336972072321023448147199877,140107916879085099124117200202263146340320902,4410449794425150322889068736051131341869451143,2223827049268214072964,17794292007043939214395012,351171728452134624060081796,57911575434293889378078057894725390927237,5746700359879882100629997445,1429402254786611563440411506617329496738727558,83556031510240572791418502976342151,99590820038486790467585500007253259094409,433535505512320204248130422661,319314619158412412584217920833576278158540768902,123475678953431146485626279356041351,74082099339899849442433402741817772424,3736965222097425048728186775278947210,54505559878304467951755236978942110043532,75698014533436896278383568727491414106744740404236175,712606013732488801301809160619653,76863018544811272097153163964286855,247080059055825323652,1186282010452778889086596,23411439809345364164707972,23919005683642643664184232670568969962885,383112689703974260629997445,10747385374337011514857165055220082702255750,370395513493523788724723556966172807,3392754425506196123445153693964479815321993,17341341102464040408130422661,1049752653291776654671766410121009521916885173894,75439243682466271800458645561804228743,14033269348663526655861767441032,11050283044682479901783622047793288600587146,9249841279547113953975980467064204,211155320823782301873616154752397109618773902,2782711004850589234980410774180844946548557386128,30216818984411147717607243109197142461243495571,148799043189962024647596360048378995137343073714411414,75946640948832737750621594621101409352718180889966862379432936849668139686554,179514934637848734162210266010999950475,106681710250639242881935183522906148493,20297346483144961218829417640974541793097220001936,598331989087380960282245,84188110952314975777460758808455] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [50094784659820527191426,14503325264763455999331632259,7566026971612188935300,21644045095512192839878018,60297216368550094641136771,113506913353794588935300,0,27449394786302264964,79084092913445767317124,1558089185506599362463364,806407592548623562522097138811504005,25540712455992692629997445,216815036608318776910583074022356363883546246,48590235092099417493300138117255,34270162151111412874104278660478218373513,48196627075476487640147199877,2233244289636971494333857889856233113222,1807496238934008205521235184007,76834761245584055219587199267080840,30460646330930889035575643903558454153,2568203661258395082908883394792587,9933036942288760250454825339025141642562145677,112816109482575904502544635546275212,8849174653907985016089555570429838,6790070547288426533811202639051481702587601553,211458800356693768149615291504019,7695908517960242683217896851507020627579618551921182882699159,125382780453460563875569269245696561879448,30994891863134047088290949775871043724382585007480221,10838397527536260996090000739467,16713060331277029380874820418609057421,2442263838405441132995877925093019791,304514256387303157708966884342302392680617603095901602692043667,1887231379608981891045045112703626,18308183990730629627152005,1823595158459634294749517855557511,3048617711417525892,5260402102275647047300,103872780946727665501828,3157501789371252452785930841622939013,1702687458876379029997445,1027351770080239389128808457035744902,154264839750500864276932344383623,237205381879120840335948260267618082523529,45465856425278975615534981,100452144375173035097687928837801606,7356262652739308552227999107811719,2493648281666486710188032363144,71405286602849762666631492111241,7833548809891281194723740810,4238337902048027758133027638414699564428,1018635710048826994768546839048365731024965261,710963938181595095791887573410612276203662,0,397044413906841491768596968045145451575677585,287643574260156216713052106928937510643204602958850150188521985172,293801916874162181368672646499981,134006702827441482383911214226585241816975,1250980184091359472563559566732,105926138141139266797662316700370931693788433125263,2914217115352162888819032767892619,10159795119596039634225532669581,166154880570494301569951192800397988240,383289870173661870211949761427,11188818275694567188821346954,6645004789228010375045,2593847837970082643954599815,15945113107482415093418119,50991249330661250562720500361,495031741497698171559390382987] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [1430732963377569826178,9095119197115225769090,3772959350116869684840596355,504181681095708935300,0,338296947377014404,350667563541955970692,1908755375670576311076484,268162785661082458537647572357,113507156285116309997445,339927778326672950108836803002025753872006,1459785643900218342734641268871,220804335451200359673411362104264984969,464026044697599775843977093,877109824015189071462477760133,2984268915581477268547831849059974,78907197311502455507334,100900830107333844725001681212049287,1431146422621172901670440571210376,4314607446117095558199229415349521289,71655818209507159667809936641162,34131953405466782332633183940938891,245107730074336117841999540794243255949,37497887908486828193357468417204750969789891398111119,4173137288401038903913582220,844364349413810030283736880993121439885,0,3583319767898594436049605686106133979697808,329790798631816843842337401400015362118358162,24508015252041455437299369926604964817332049557,293382993016620674136851193723965680108705654610328,2236106881938545451104599548941978450357144844080119258524,252574207420844809401977453351817417777717664,11671204055923975120430005388730939335412830196382140049266779677856891031496358,51756296428068185054894156579672281569991313364886,381202722332431646168968044538573843807603131985256880793,2801126121247974799978689888871164290689114014,27328836215316439815725934883594945011534222823154146081219491,1373631658078148903659733844853298580,39107107874040184192230563726351594921761176,12343236491221676045354277109485536477646618762976669,173978831259769585502944279110840940600005266,1302052066243927160607402843546646253711,246880523391555290176465554305949613800449938066,431999997027288113705350499724,1281184824209887352306548455896223374,3886085248804962305600706998143883,12597470063058053254569437530762,442283149107690375045,6627723910281605252998,590009096814354618005717705048622983,6327913476132836640903,202173871769140693641,1393147815421451887086474,119051089066371400531099472049245324] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [40799999205130339714,3054946517526938754,2555462742582677898114,190534228277621768356738,87583118288592583099010,33568088720412935300,0,1188171521009485444,374362286828489377412,76353315133605047076484,636002038164606612100253060,83131232466041936381317,26956370095915501445,876532539379781073900608325254,1589943240695227488730843271,1105255816710606971179142258068106,362612741755415660421,72061819054321240914381801093,103815717903858827101830,5248989437369088313478,8600353021942693225400199,1333534995096010629643929991,3915392315101368113736890618055049,110576219689741948054375305,794316425856984199586337723981007754,8491590726656871636042833853583691148,453048599090097448521451130201542542,26208166989929470480802928967853248912,442672312834103553452221716747220456595,26269461622826833895364314094579632555231591130417752582016868951643788908182,16375871012967649742219,68028148013839415934591499931276,0,1415897242479584436444070014194063,7633068908784733838060074921711932305,11246799795074668953600006476174739,26447905254603751353568995743895,23176446941541302592652684040741024137872776091,16377942361182111136138856605652839864728,1101857249985745541194008113232996888954183068,126551552682733705295262539307961615036687009,0,24869488146108752326778774572394809062364821,5904404472777588734927134141878534486137497,4575942413010147758992197076337155088029,159779749243398461337461598871943819535266,5016114399112554141546928646752816690061892870419622056,1918435840196689865758829036308001100691,271793559282645966221702499982,27530169819626375045,441872058993030039430,9850020875655220538716096391,147403811485669128439943,80999776203049576255752328] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [561713019782530,1528997327917122690,113983510036972417,3145543483926938240,24688002291283886465,35380019458478342786,2320040547613574017,462066931206292353,21606606173440024590451329,1197896289081502067753345,504181681095708935043,68017011788086474081155,146843656261895300,146622813355279746,203302981347738754,213312700770934654927746,356566179181069185,248040567380582332662401,7701922378262515974786,261859240248845661209218,2229067960553735300,0,3435252299171460,1453622404235495044,44039271970777499268,1397129578723550630675844,1528726277416397995935365,174404795431376339635013496702598,64722256686754490844805,56851618333577418422194767750,8116292862555495367542663,277429701650253701,92670269005203321139725957,77296293184222140672739206,4346061970939280433351366792903624583,2496247456447170694,70789298500907188005079175,32924972288898434336057010194567,0,2064824864177683335560,986131793842006543407942281,16007437538472739161991929039755,40172795286830352005,568813830755403925382,43480875621913666422662,10183327949042493851783,43814830968693621869687114377,1115060742495264409908866156301195,19746533100586372,3435922314069636,1746323669526939268,2424600455098323338885,3048644512013453190,20843018695975418712339810182,17771659141283904680311752583,5460774711558775539590,2496268072290191495,5874930574828010375303,161827261877073355988831413111177,4443160203386521221,827073894320728868742,597323658676062707222663,3015836185513755595065624969] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [419979099145602,68672248972417,14689492543898240,4071793446644514943,979465432836385963902,24687991571045515134,291215454477746273918,8267350026611753345,1205080412116976513,203290611841926016,121475251153169186943,25499557321303490431,1418352726348782600832,45850900965915525760,60074381174359401333119,10319215372937755525503,37956128457359345001332862,184292061665041585753260158,18556633489584895207505789,245637585865117620338557,4175242657919748839418461821,86200555370359466827029053310,202733239511970710715160561024895,5746700208046080066588934015,59600108831545340484024238207,459712560746370040756365787264,25540706382643266588934272,3545499289585788019471057280,1042446555360967051503042945,113506913353794588934529,277700364718795805491102337,61223314619733888828034,504181681095708934786,338297759125832577,73287277031501747880577,31166028433602453714181063298,268111264309389132931,22957364877409224068,75664120989957194228900791942,2229067960553735043,26165683921178756226,912876585094125618306,39554667843035659928449,202515321318505648801284737,1577925397305502067753345,83090973803105263106098051,2505128838174364304516,37441806916486532,1769281964110403241605,21411922847685723057063814,5713254410482748589958,583761757375675341645907847,9437451915527300,0,43533805389188,140222109156740,122771807676827269,10392996239476614,9209500520866285446,46426347685030299783,2506072529144220297,0] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [665736807809,614326385934719,4813176625528702,13477409823293566,126381568792035455,1082131821224402256512,28400887787941888641,473066343720772069486789507,2293735916574364304516,3870378975318672002,16631749769724546,55980620678272,4813228165136511,944680006720847742,5689710697611390,2654271088786472599422,459690044280100978815,1734646073451592982692225,2229067960553734529,883942941164415,2154254294625451902,108346983936262014,2319990167647190910,2318901938486457303168,13479471407596158,2108973356366790269,1628335025227398781,335959107166741298814,0,3870446088477639295,2611851575852072599422,135927964771427683499646,0,70740832458863969409,18276498673169238323397250,502424309031629549176195,72972704447968099599747,412380759315592964703363,39747200879947492643472259,5486828200046406764164,45985620140490629627151747,2017255083831920606811900038251395,1967274418475153524808590067332,83766351048618267956135462209156,11101510761414131254502896884221572,773472316315723212959332392485813454469,1958457841228762091562488426143202707334,10456087391469645030127607186967592395447044231,901891609964239669855497502084422116412041,219228311696277388879901199426987917909140378261125541170059,3216446179026086932454259439143046,23273652441513642678717160833121982531930247,4930770305258426816834554325731871112,2560167983718053839893292097084109558003605203683100101565231214856585,296086562673929861375692737910831145585289,344281070657106321053722552306652974476,1123880491602250372940540103958499215,40380405143047195696976396252516747143,1150953379894285659040478036067974,10572493535293564908755912326,412837741396702168709,44275760019970649816729221,2588497536743055578955482757,36371853411845255463911461505828229,22208496459425251311584645,146843656261895043,0,9437451915527300,0,558788147053957,0,3023673853060] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [5712747562635561736052968359041,43521808736283547847734394879999999991544447361,32598295769707793315265035739693182,1285368201584974455624356186915969,314445068119648633199853740031999999999991544447361,14375848434438487604072101659508047998,289207845356547010100619085153928321,29701973139299450178995642950860799999999999991561224577,6339749159587349190164158804987008352382,65071765205222427090905571645857039489,3305519028138834230518465333877893119999999999999991578001793,2795829379378020778273309290742625545060478,14641147171175040243818150144692185040001,36443347285230647391466080306002979327999999999999999991578001793,1232960756305707161287227634537173118355603582,3294258113514384002194363351302109137044609,5666940845671485458465834037323412788331199999999999999999991594779009,543735693530816858110285670966770407530905567358,741208075540736400019749270161718861705086081,1000802005371234862160725662341484656700722479999999999999999999991611556225,239787440847090234426479545453568643267213343686782,166771816996665690000177743431455469634817459329,15637531333925544721261338474085697760948768061999999999999999999999991611556225,105746261413566793382076071626038777722740899691200638,37523658824249780250001599690883099226592828818561,3634101758911660256125403368146423215325798352682049999999999999999999999991628333441,46634101283382955881495534915812236030105820159176441982,8442823235456200556250014397217947893039214931051649,936596928552049275602968083151490930959166697374676269999999999999999999999999991645110657,20565638665971883543739530783831758304766060425814252552318,1899635227977645125156250129574961531037352813851149441,19691950422806836019552403948260096823416479812302568075812499999999999999999999999991645110657,9069446651693600642789133074643432472341237191389701579309182,427417926294970153160156251166174653779336175204132029569,6404286782657633462089731829242101275349056454337683185116241015624999999999999999999999991661887873,3999625973396877883470007685908516363841940242295294001537974398,96169033416368284461035156260495571884014025576716659950721,2271854597714445851704092118201077035351867792434824771680816663300781249999999999999999999999991678665089,1763835054268023146610273389485572580246150738620256560183039328382,21638032518682864003732910156344460146956126230190329411241089,61851241422775788312643907918024322287454600649038104409010233646895019531249999999999999999999999991678665089,777851258932198207655130564763136759662679171557445430175322706378878,0,25787903194174626720698274123325157939542594013715748945936109825047966830519291721244445919460720486111111111111111111186238767488,2294877068307560490844613564296313054386651772434430940667363948838749284520815477571909335482496,2685076236636506596333185416742869931035076215688129366779867321237252189508932819058045,12318557951807032355619840782389083775698974505723463946965302516050124651835383166573653731937488636038536123316894910415232,20141079312106022850432208419652860916707700548263696533509323297357038977816422427489091027072,1032324581559595000512566480869999973485380786835412144929749529484786182324177960317,6356236399614613277125783219427099067730640944665510531999947111046095425808227223116220831152711005225805808598483328,1927498719096311210771014941908827074265412552892356459302460794490733575308059995111552,396895263959859669555004414021530170522774913592905783535347546586344841925459325,54662725635440125877192174296979876695061450724007644721407575820749512413731672722362916531039949045768364458368,485638190151897966458882389190833974304172280291501084795944742734292385283180691584,152593334855770730317187394856412985563746321588788504314903118696821844704637,34881759511248928454068717306378361128300303941761018210097157480318336118147781684561100198079996447588736,122357820647996464212366437185899212472706550505214833786694678397605233631002752,58667179875344379206915568956714161160365062746474122198709607945988046205,24364099759886432211874632086853922473174961601669639184421739559339658636557347720675877877701247360,611500103667211115940117785820700320206672811644519693606870413574272,22555624711781768245642279491262978546990139668886096105299589459967357,276208774160079268689982113037324637673974861290792175286151950271548733214162646194926354530688,4549566945139997992643407208950470569921511490386393761082459314815104,8671904925713867068682152825076374355128445867768321420067837410685,247024847998508111535891980973934171578058829674353966346153846153846153846153899760451968,1749160686328334483907499888101411174397543608947003403561028649088,3334065715384031937209593839393332474480073731864787095772036477,20982225345475313737627241838126119231966333323339413417659723840966853969609088,607286440999320588888504567605142711763377645518594235883946112,1281839952089208741718445714905523656053080968805713501584765,3848193116712838672401068157957928230357360470830638082845346589023435808801152,803508797454821320619205333597765299327931377759912064,492825817796701721508563539381282100050545414628414946685,584558847519632639895964888843635571414506720101387056672210571198848,56341505647875073577874724097282210521692217744130176,189475516261738947353431323920510417685573759920078205,490684012318449755602177362991878263417211681333649057677016859008,30343922839669076662689347267061099911198909579493504,2183213969250014854526843136236926290664455549,29342060357975967490157031268340296046669267817239681597824,557560209485159162536921344941480811453141319808,2004787850551009369660018843350377942842749,28968404286577158498204983058241176576000000998395838848,2773484101533382629958987978107283649641676928,43938375533263150794935814858664061271421] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [1575377249539097729,10650362608344774115713,4443168037406867582,9907407628168955009,6299228582182903477338497,25798835710550179966,2229030776114432279681,734447455227084791460561281,861868501567142837190782,501530701190733362201729,25820603557630443519991477338497,380083605403890432037978238,112844396757026879731500161,14376508648163369811967999991510892929,167616866349030689555508985982,25389989171233081797055186049,3381512727098615247667199999991494115713,73919038027215769160279537057918,0,2935511468648790367762783184649212519130316767616,67135783150624560033148770730592283417215104,27413619085499884641393175415321494912381,39083203123799581648209411809280000032028197248,184491961380195227421639478182272,0,19053285923240977044867403646860669,674980176488331248717189443736515674496,418349271044294201631693701504,6897735825137090257442133559065346433,1425470977751638424109520616829,2625080710648774676617951396987264,948654721526118257927487872,55130104520049414329685559082123648,1492021792522232974538809333154176,3902556278681199214263133110657,8235920290041552426896555389,51496566659152048685646222688640,1493236700572071539868032,639388512177165091481571382860825395584,2650417287318549018179641383485824,212661911764343729298280748788515200,1692608169528060910413906561,518339499471298268055990271871,25798793448071986813,430690102708202520019586,196922083470114718336,1715852461619787432320,598043776289151706628736,15346900652996743959577216,25731631771756898666730914176,427453023236359229284647553,50773047171353928007680028001337214,2785057384981277765949031298,40063261358023429911968804339583,99792818296363656773759,4482151876294318232985457109210983727489,74601848973871590911606911,213009155055908031134138753,501330265605129994110,18545446678517875586,1057137298374278160416895,0,138781852426832019069,412117294794244994,10245789794810646855551] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [608790844275740887886765831620618529605425398400,12784597357476983258181216348171396852058406617727,877537099974984052356660712270639155030149769475740189613059507074,3088723731188931339292910058039226858693112813944446,268476544507016648145606905377789992772046812185215,13830521138947673688722187925841579692579089963384068894554817410,120242136136711815075046957213717225181456143670469625740926,5638012008837636362562351295397543123127042673050239,3199280802160194415754967432721390161125372948343707880443091460471227266,1362127164748586507455983900949616085060841018656652926,118398252185590363613801114728707181146373144413569664,2486361278679481178051395846923580547076754510325056127,13823801353713687560874243346355620351498355656179363456621939818896851842,600698079594845143881639556412692740461200631500825001598,52213586852269104739056940695722552931981053291462230655,1460577262452600037205040745646946577059422500204224014345750505744501389493122,142597673492704178201230780318292581864783901253655383110129385086,1096486213490752357427399407549786683185116523482742620799,112464449208850202864787592856666252640398937756633123012514407621992098459648898,264907853127469852637494125679054855888950978632797757996670,23026191801850675189922500056357248099503722816897642758784,483550027838864178988371897137080371964421746853178805158527,666801719359272852785325110914886334393130365045884854215219994392871917033873572738,116824363217684992711394039055952396257527385714740409002983038,10154550584616147758755808027739424327529769589835432934343295,51343732390664009664470032815639351916692319536260959795581789356904457867556282532738,2453311627567063224393432973671272907566074835951179386325139070,213245735285895009224838056951676899677548202775239960052204159,3953467394081128744164192518831354243437942705768226038889038257895582678709315687515010,51519544179543876215367725121310833216619930853177778202059308670,4478156807815721161611311209759059160223404895461502617464701568,94041292964130144393837535356012482195803365133675114469192204927,19801444058123199269530868642651058708917608071192390232372545289281417202342483941897763725738882,22720118982898572521107111862276281676612942801447127377666612756094,1974867152246733032270588242329478845769689097752556840905649259135,1804888329822039948959511302594756474392856088669175254868477823217934866382922320094813324162,477122498640870022943249324323228579592010931659110898880641920761470,41472243844136147289055730153433606059884598931981592543484891464319,138976401396297076069882370299679517652869347243406206675459159196990862965151646754900548092802,10019572471581820061095442178315068866018952972986862700708106179018366,870916414140809267231329414856731774800007297005891437583864984339072,0,81385957834103894701943401903259603962639227344517417968638033729003906250000000000000000002583590764414,54929601360354733631528611725305715269914325154349996024227613194638251890862949507,136578035774762030318754639576813725408919942512761836065883316410885747742500732185734118781,46444736284395851467993382549975300689505846786977604017722189265332031250000000000000000002583607541630,1569417181724420960900817477879434297561696841246428003461087998723831109595137155,515798866591916426640186934654822314475487145528403222560375501070239114584615891975347993981,7051996864093005609224850441558697413371511504965925706227660779267392198236739846897535,3511889322060348345579275295869036025235835901318242579500900691406250000000000000000002583607541630,1281156883040343641551687737376437428734957762239856963569781590553456462234755,158756191625705271348649542086406286915887990171799766176480185603344819816060504300944765,669564289234250294492055486372526859832654544278287467143028906250000000000000000002583590764414,36604482372581246901476792535993601232915854581422750615881618519201337803907,20188318983391924396803575592939702707402831850875191925704401813765615123899172879741,8105507754387313516718180586786083664760427890638062083125871406250000000000000000002583624318846,544453371276176767423748973705911959250000000000000009679187724108931,416040017854473013094015179459226163358992872267253100744699141752031920200586722685,48709643427176202455464046574560487445113200627546465511526607717644626020209360767,114593282882496904011717691821402145879202636718159856250000000000000000002583557209982,853748860001894971463015712238074987289988421634494705311374619927872643,915496713723695319808587490985641789973575857092514699447936660535805982375293,5508521977852851801395965560871560730825769937706491346250000000000000000002583590764414,34845015761675313115119963475420674000000000000009679187724108931,2984141784315340282839131548787849134216493428071236488898037972936245955886461,1518286667718645425403903241383069834481196522154270144250000000000000000002583607541630,696937844899506099153485036036108950204536569940993580880289398490243,452210685713353424142278609835840021088769281054196582929318131728035970429,63286818700401527144128499833781667607159682193290289519542031695590031231,2195247334346991132993478380825054580526243055770000000000000000002583557209982,568928852979188652370249457258272640777254971753450182380167070851,1147474715629706416048908345748193002061649665310463820731159219895677,16998470956079381041092620143938438492705651695261154000000000000000002583624318846,89203240349888801574754060673078400000000009679187724108931,441101718088693111120723378229273665868059280248299844588169682170772861,8680853300087666498641528101819149709697044127230800000000000000002583607541630,464431716717705022344236110136283120589971313174988469609661571,110278478452270276390137308662680219001008176384036900309955225156989,21429033713976433926600454431046394228258079947933002231807871,42054043114368671587969989891118345056089232000000000000002583557209982,5709007382392883301157485384617353846161912147724108931,2066063684154334432592520261817663849173443822346237890362749,875078262693815144113318585062116851388098277846400000000000002583641096062,228360295295715332106497076925440000009679187724108931,65201568755092839958077820880105350449873273560999003002199178621] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [425677098874972918991913600,9792578244361849429481849471,255567224415469535633918041342051202,2166790138412028705421805059710,187679709577843191143507001983,12522512572583920033129796258232501122,2293653767322569848847159632428670,3941098433475949028402115215999,1437449848995754612893538588249195394,952699516267545448769486858583678,82763066911052908246242777203328,1738023023252319898435589016486527,1473294285699918787387150269500340520059778,419906473629937204319088840179547774,36498482968582252758490902431892095,72191420000955412504846097241892325265998722,1218941275741569237122136996434455658110,766468762367862112573506672882975359,2157072190398105485193058461538588249195394,37767318364361006891083851570574490959486,16095844009709557060314299321588744832,338012449972196602994162269422809612927,436661907890909980304496382239366713649941135959098242,81662880332726554563656739484663267032702,7098261449374031629203606508191447351935,416169170214521442966078740230184490496591491466114,1714920479731086756018375777284884741062270,149063611373896280627044433540628743291519,3236956455629380504248245661538461538588249195394,36013331141009757639250119390549036907986558,3130335838851820633836331027773202431574656,65736999282588119583230619903316429723763327,55706168508573343657499673081248417814792636359671948804994,15881878629984983068909325163938464260209868414,1380476984934347101388115440076544464788750975,2399132448621847255357980241195970952032249296498444174210,101391354176846523287064500239362547126638416880565886,28990040203606708951846271018515308770320548479,4857457781228784883850355153538461538461538588249195394,7003908653634466765557576740810574296396180061822,0,3548842543118103605253222882982499058643569280000000000002583590764414,9134411811828613296299415385009230770843987724108931,1884586933072935968448955436697728270616880813911423679869,25231161277802286976008565210644329854349336447414752608127,806546664366170866456205514955299982771200000000002583557209982,14615058898925781851976615387766161912147724108931,214400771495859299975578600280003250507697650192940629373,582678496452766154931835922090181834362396554240000000002583691427710,584602355957031370395323080704009679187724108931,9637787024043051552477713953714971071857931726170303331709,29196415428699364870977252229497093710848000000002583590764414,23384094238281274079064616014770843987724108931,6558290580094504687690209750929181426620820548430691709,4003923138215366202566769570709112872323258613631,581693894511131958586025759460433920000002583540432766,37414550781250963162584489353523539724108931,3237848820751811151183516667647753898912402051792253,8872331067131655135678509686784000002583506878334,4810313516494943374320734556944564953993675907,21653011065607522437500524040483635652641897615934827363709,1622515055938428536255606438982577356800002583607541630,59863281250038526503359409166266124108931,12653881111296707211113131001768726256254333,45186958236523852948368083773167654521634687,51048100388385799324013494272002583506878334,95781250001541060140425859084044108931,40059954726378623488614962448743521939717501,3477774599306460251161877898854402583557209982,3831250000308212033126415511308108931,1947139936840562611419349967773852007234941,554854632938075273499770882583490101118,153250000061642406423633374988108931,1138181246828449716048229443881987571069,748115890175657723388585995977981823,582313300717746436762710837783540432766,245200002465697273272968398668931,1044540275206410647441349076874001789,78464493144286169623456546942,9808000493139253017751308108931,4255859878506835900976095919741,8293966869480356017654911282350031747,3196055687025736225325443839066753,46711099644011654674911779094100734869631,12521130901314534844742253676313644185715073] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [33435393668906456548225,34573669781441754804110197119,7530920200625172911326080,5222122766574240136954228236321409,296712277359946325020103065894782,76521080007644809066563806167270531,20148468595179041764786344918397,541787247798148645006843197030783,252194486798757698600240341418624,112726842668258847436427247275750032001,448739844774214066765811121591058302,93738327412642443234470841359855223939,28027007938088720447239820735496681782653,50191938600763182271406178206079,191795154450036714714886786024309376,358992310251272786788168489868769179652620929,536321676161207870069145587121591058302,114829451296249217169483144209175243097219,19009186846939727535946282169165917814141,1224982125863452203204930167182578971541887,60915497901444323201864909868597888,65041850025082757095261512247121860002433,219057863689198448731561328639987143082671998,61269531249808127070373140156980014515331,12546842973891423117497980342571321757105533,430101337651083471357884483338624,297270900508262264431943050854722043157578111,159218014851606648520157763628873987013145828866098050,13188383367538488273771708592836671798909,813375298673979965152678480284546649785732,471710226016769581062516734264987456026447668412030,0,30337981666728280166391992403386048715692623887310493286527,128866842207850844757790735846319286906513881596802,234054558194526301320802768658717074358141,803355126066152413591406260644906372,7791600112164604080859281644367141502590,18784293386404464653637147303638249183710651787654742610772867,28988441718681583669610657492336768,29338970557902110411577928571184547348316287,25560518715091173420202195351655403586434,89583629089642318899237185748861,15868743350643903176782244906372,2900932037805879653742771838,6078370929754238894728430689696461039161672835,201207269695368436363769792641858311257982,3497495456354240931776045996206635895391106,0,80304744024236157413649186686,61283221354081357043783285191508867,356895080336532212325219008895,61271366722795374377006042153858,115833982566944012873045763722149501,70527752382601501109114799492,35813982020360631270604414,11558169160884220319847026859637375361,10190764403229401983815483262,154075205552151823793704325114725250,233855607758957562261307293822,15790081458564013788917972122173425681282,214983021843982495997298531729536,1968000417720969445552974627456,1630421038023461381642238866850893169282,513891715436771872204234539958913,24756770541298281034050096765753131135,9410292077147162183031418056165524354,329427156225051195266772197871804711039,2241595965930022665035312460146599356826498,400493792719101552267171588745782842589568,16742833256797410465341612540659438150667225312690817,0] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [551734948411635499390,26459629407380539468645251,2398247326911649907584,15246584268947895771549958785,7577455759483195785117822,50991249303433458689996194947,742707581459644724999291501949,78239438785385897377684161153,132172197893745792024053973119,37097896069312322040905481098461825,942655027892023361365040267392,8166227058264457705914751,0,1942085013747984680222007132543,630153884313556345407308674,33383766312327226216772754570877,2114780706467449998980740842884,442148620063882440965758,3495122267960548232813249152,59556806435753430745035370103424,307633703482558496558427570560,7440252948090339033696492946049,11042919350022736092231339629248639,11247292737949399395570620320399108568482689,1553293810312677208625723670475990143055593599,0,9927625639119740136518379468795051902,212617464881570650039270591053517047797679236,78769235544437471120747298943,2818625798164696874715220952381293443,121292579325356277143722688638,31452394524505278832102764348547,442148640606590758649725,0,2659860336775767892035609225324626818,6134596552379066073007470117384214536096350336,40320103210279037435124024193,1567286216835824599821353600,3910327283970628311532416899007526929400193,158624547583533927279938751814250430335,29936127340528007605741110001115351646078,10711523427191767298929549280082249188214080644,201656870763813956386686,848347640508855593912730755,4249092234956459957386877,0,120381883103410707988863,76130337525442027816065,791765846169397657543679115392,3453583025436404308638793597,2900947084518918669021250948,5458702037560942755454,30478650391668831137678197890,20896260232999268468008255615,11290461929327582122459019838080,2143106102598313734149558946202497,47951491700530984585128059677047467512143576959,1005653629729134561348795212813860734,2485723494236870076236510943660040310695769116948142719875,1567286161274182425127322240,98454635122354291136818351534300949938304,161908465891418541860538612329971583,5458704320095542411133,512658685177954239421289561338781517972355,5418480223732770097087087489,1311021308109085011943630389478017,55316729921605922336915545019563176458067410815,37933215808698443357172760703,265613484662492956273989091969,626000064102169627755783164953217,0,157874933300504838863633612157,103384336432443431223936,14963646105201024943948416,37206814371542401200149862973824,0,272281432489738428909824999551,26415109656953673159049073293362051,601333836106621593963519442814,1234042445861808121359377823498601604] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [660661679209677954,1113965098853504024702,28775278761828333749121,906699239205207687989264768,17421088797152972432900479,25947428712567867476333986690,421635726309686883079257982,4541540208205062903026703041410,311289379118429474712172200063,41449695527550598199642714898817,99936089647971659637948801,224306122526909169565822,55754164902547010192257,28853202342317088780637602176,8726630385267739161887103,31784875029166809213537146274690,206046277725769016237046726526,941520571446275983972757504899,1474828811292782757425782555009,167690535247056203776127,855249660803336132230404801152,5181688703590412006944264895562369,6772923790065462737838985609086,54441428966663564450079793502913667,4033595568747280736921037109295414653,41600021285884829100069257600,529517903779548425681216232128639,0,4114487754194282504559206852690304,384000039158504196130636673,9267773673425674830033813631,2956743258683747330650445340443521,37293172945993708561400209361502335,25511205815149985783275875647783552,2667981910735224972704774989627490945,145529937730160754057023865678299007,881229165803294564101858940906733696,14763233716236346697431789290862722383486,295691687158123398101266665275006,8842636945696516899456,1010788460885709670220417,9858583869941092708471963518,639606796757178071128376451,746342034030587095801757309,239950848969061469683215139971,167922781379565285100595806079,2604395725446552414012742438146506880,92808462257454973,21300560296593856824450,1089557491277664234930303,75594797406907298436322853248,641651519958724259354935937,952722079269520648496681746302,62234884756041982401352564966531,1692723722160322599624736381,45738893489759481079555306127852675,74057694658709539601543050919807,110838603033796405318811518,750104080006616034526331777,25701420199776529117004071552,1060883090928549508552625193343,1617469373565408896938129569907842,313475400040462196568844500861,46724602692429365257015509496726916,35813982020360631270604414,25389989171171359766937175171,35813982205244903050542973,94361992525771701613360776164633144528634755,960220479504126088039381394944952130457112576642,442148640606590758649469,13434725037044599055888601619260745417860,20076335129784103638846870932128386,120954209720329281182852349823,1975467879215419080008958080,525068453814653256322] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [49735923184796287,45373625147525858178,72584513717325491437182,762107088754279039,22041760404988416045187970,73275287377423728510,129386399203346185747399554,954206547911596543410303,3464910696297683302924583296,419756223623418202044859009,1768826627910000968015572321337214,2821052131577034615707239298,41238045943539101083413730393983,3556925338569245311,5292556381624431903618,542843226172533126561406,2193051669509162762880,13878937671255360433980031,904455809040516791454237229954,9206340787525327486287486,1070294798862402097087103,2172237729862931693253888803714,187644088369216304502112126,4789398100498752473537573979010,185582341343842457403514781824,9966051450722455670336225919,750648567110379478685156226,4776818713501527801312935550,0,2668264898872798612012948160638,392320098627858682444760908931,7259900664045668665203301121405,91315138798803062824286155866753,412596359203870464278971074307028867645568,323456224612999291750892797823,5025641154291919776546942,2860732585142369153260267472003,52821619211353211938366965251453,3177940431026173500385556101890690,8166226861507126793306238,1596857973142285577192578,49861545071473316483077786271614,517456849774098573764428417,21153528948455144502779342651776,206046277725759760754322538880,19804332468687919495021296976257,8343441742240366771404413,8258659154185420720576824450,425600013431040133554751307903,6736000807666500845393072521600,38885544640288960857652798446273153,4586388523396730420599336659419264,6424227892354023427841076723582,1222530651725977346985974846480979562103169,305105311808537464007456621185,371715971317953903445836159,464535295525761687272653440,1824726708128869764915410122343041,40283165349379307733579806637951,635594553085566616809586851967,63432350087256110879778161821864991883906,202947945499652200914674593193754495,1778910733056380000960638,29422870587018597632214147,985474802264383335723411012989,30119457600362608881379279489,14869274271734314446258559,11884720359837169880867897985,12651353279491660077960368586623,12273887575155385732822420302028046207,3556912762905002111,198343072330275291759234,13966854246394658942,1613254917949736780931,163845706756365844093,24753203141877876681573507,215008178861803399380863,2743409629232091373899121282] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [244574814260319464909350231520859283467259386676863872106878,199487016028810754039930940358163587005584930059713660588549046006970811523,1931762772954450423939917158515864094481303912187963755298173,38724415906625773217840436803406684608683892114304,100498170836712897240850439941396143443038346109512608572919273867709404971649,28038906001998658228516686127415451018189456476392336926657785237375987261806897109804455264126,813545681345271660775631065075716326352287761547891093497459081858,16149052598106257057566192606698327223089661660139492102324990607742,635752470294851919859009084482485707788529956330587633831836353667,1083519831520995646275911865339726913136272317374928012817037659307389,8712993578990798974048563931230660161478034500715392,46950298401999894633029498313044306034145866306157191473626970403083162714753,2396662406646814550115481545971952921472369541466203652675418194116624062036280426447920017205199863678,885951357234334954906952079777391618234500785789069331235782535512706,32701831511165170541571540029363262533170837902848176870969576916091263,1960423555272929769161237075381075941453302189978125184,13246625595380287260371498114439094463603103692923356263903480780670380983940051884147329,4683246151396193160122431056241939302557906039225144981173798441886901855468750000000000026212722542625193854,937900834247645819643784328458104862344217301354588266290553626546736824962,7679892396742756293164287728763449641249941066063331346685939589514696687998,35504402999268320238080319853112439725838402725349504124944008873844827062006970811523,748404478130009157968990452049309951256744021013294574686875043331453,441095299936409198061281133678429683473079719589274813312,129830177460322195438901053019616470247690642400273451148344331231958868025247963130364265089,79562159356094905543615792306602178471736004360934693977469578385353088378906250000000000026212722542608416638,18376303012740759124550287632365437363877938967823950875089592262431160190484682474114,19975400123927909118520312382513732806683322525285078353918292886043918459830654,322378495120710167341738531059121475459002066207825675845787958041033630820631676035,3812628647084274570841528885597409993583638063358826256247790328038240186105213,99246442485692069563788280203105867151257717476182945006464,1272465569288617837496669220645260892452215897560897823534418507528545213667095904437198161019521,21305281434225292419859091895903670487272696000352699236089924702872851122610888044766912701681915736243380576378764033918,66693814316465170519680803277110561416321701217762854067560393917577357309750210851865218,51956015722336491617271332506918219032791451920578577913096319003977560835871572351,26134564012547163273068633387665888541762429676749670843890575664240093340730240,4894867978071159646875801855258822575974341012273123260346324416754725596390414589466366320367014794182167724655233,218253957688334653971308806798091257440879430862434001088680707135894594935039078418214124596321084744847565020992879099774,1163075293127147189205819051038952652059070078046357987155723602148890134443222736633430658,135137596893797214696522735850494287704314039615715690129219098923640220252621093568894,7580505682035829407860464543219415350128879011915419534512662008083040068150413383775036015747,289947228886917953554824527718565384201310309789734138580075777711213276921213,0,27707362193533890667192350566191685943152296854199374464427979959673270925332442347339663664379200654246015,26411697324354710598794212901752327850600572931394014782944002963287707468137358032728084040270283278444074243810973287298,152819896076126483658712574666588701109484973493719167211837307527635113183477263847495083186603700996863940322121763846107988095,330525632377368879717743898782689216814742794241054310698891368083331551695421149643137,2754965070690337604772716939269703364702371497093463515429709381356802569035538304695933,167866403213085979959274390066161350436903214470785377865125070792422065772529028,366061502244709829683617104370719795831576136689313876973160191064110930717736318154145406,1956596440472699009039462889917950515481410058658979083924186422359872303550886866115183015545851314303,48491349302273900692225516383003653834746215229070977412674276269078313676641811200007792085002840812971622695810,37634986294295307899334101845798667161753294094087508734774805903859686492837409468533429666786081476569849427672422352077619327,864355960585340991433124439868114970793249032430278439323728285633252689680550429057,169280577016408827542242133650239603737880790108132990170199726170499561329893851627133,18457717640357040898927923451211092357822747852524474959877185876875576708,140738755188277520062905461119077199473885480953690226137832988729951352660480355303038,182942409158117168869057841360127563843222094963938692787621545949230156791400301005597265912627327,9275736268100175928686329472065201790572930743761108474617089687924607326606794724973169923563872457044265370498,586413714847428970526820024347379630613625569731926027480161564533069854447257817706580112742596647223423,142870808308242350110955776223431177945663132920064644032895752137275200308871553,2413866360451446294258972458302421186242765485721126464894843413908532848852606,13104738398117238671731472491281834202804872299947742716087819873486516647636289322093776175231,173829880776225631616467635015558212748648041094334567586512790099899275630973029659325606855928506904576898,28676889571491465134080885341453353739230293217710810022039933381967753500691929417056807400065368191,3729911500118753308114093546047813946431676829507349271849014108030251923767681,210285817251188117661654291602474905068761636416039371570358651640472269848189,129981081406972146126621574945991837844216395703954538893891887425750404,359474350607862111031079208412480947229994963013659659381924776927919742,925410521722847162669184280694784140667505849646257525533085154229288562922316783140700287,1063881957646802991247575237517379809393426760662653089154517425212179856320666220292579766116320130,1402361463714189697984296803826756992449860347456219506358743556649079823210030866231631639117951,19744141806448932022858187743629596771920671802193978566692852340949407334785,4935979291959339420786324308733726172564364976124382707374599418615406100093,47642595485849590511030036289775597702372278150179773371405075844,330095822413096520689696242803012807294823562754004951937732235591294,3136991991363767680689535661085726837701760154689078942694949639318653400214896767,18963492100165896130748786431681948003595296317869955659869275613973740151616144742171925356866700215016850306,2177743562495932779946213446072473988815171137547383798441851489128048457187455,65345617215220845468293864782671893379862973448372535555528113357185,1519230314545870667476364325441391537510961421626361841773231701347106430,7514701446028586041099674448367415903553454945967296979018960491561186400899541729407,15877656996212141445665575356561769113528207755398072267944151611585198949419351103908490320609376830338,444894283836818610165659816659836282624760528339338870674040197868139276780601471,194954352206534128509350345106184759296432289647179568257158319960064385] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [780119520900753127265816424130642816,762411723203168761520602003650014627229631480449,4533856299388308719196499137254979913509498741900803966,3042951967653310015387941131037024477528188879490,7043817744584419001445849675956606,5024724718631061647220027889957051961553939956867,12870298339781926596776029745822281941220733,344032708717285047232230787488187253632,3026012129393372985240918649961334019433661055861377,44436326346306071462846802579175527289166155951174653935486,1456524570605462630496236745837341777620791034498,1584858992552966446213012526555300222,188135834515417457559205759861648568143086584963,1378062689946815241190462055527572968190590942589,151718424544323182092385829035401256469376,12010242141562297190788722937351667299365130369996391041,435520435446326140493769713409383406703955574272335833442123646,1621882695832092361691525306817228782071883858562,2101166099640458050807081091988347745519735852496945535,66907825224046527589108899070443041715225472,14944552889010281122261049530517636487122904769747433225472803457,1296909813500092660073990150517304808213094903559655065208370576757391230,14720606274764121589011649414809994150540870146830867989122,8339528249475929776977545394222970345091692889347624894846,139087599175996380238460962944553100258742050801618033935491,1634273483383331544476779803698248111804723632535600509,29506350923804518705374325226257914276438180736,355834492698230068447957115489745768154986449428915321933949862529,382332667890763105853605798585059259451740408424059158039695455974569915244445566,360560626432930893227784373020551352323460489344807981943980674,33099587622169965284830366910703209132693095499355176243921278,345843637420382008000119664538105147768308030885786256515,1779723823399142095659934324050089991640856391514134248829,13012300757397792749417273131405473044920965104512,2334630106593087479086978003851789911393305642789488545681141374681729,27908077846091255853669921535856662345724020120443084966087766330099990313067708286,536132163966408690145043779434921162433775208428276109378178,54122186492210868336378420583720304975083027932673829077375,5738424634012426602496142212309445208504342671360896,14069999886676545641977421418898178671975414467589681412004345865905075749505,27103253608068951926870230094847310279520002232603250146034255751192187711057334519889790,634907330182669116617846996505664627937031479833813221212802,0,11950578419116192180178736610370523350186861051986278647605812625021,100645997056836155901365987437171050030735102913787372931220868,311000908327575865917975762196002792271512747446018821422718,325876215950330778769511527120670490027281533039551023759468675477896488517759,8533245380709640609239707738782429704502945577415667795123647430373217806714180220014068610,20921273209273938735414540178600793293146421946461684823711667159167,103397805965073868144027444189153901670010946629363791430587814871425,143921008964077479764960224784205961674006230371491725164704530045,122973866479864106276382790408071986476335378119392527748,2835120888943316729998726614222408575847793524350,644955400191825071040757725227600616941630443101208465605863672164527603839,13726870592647512998911604386946816658294916891504474036191628558273615180630868657026,262853786470053113820078392023835577852372778466556860661887,2315169640036938227718596339577631949140609542461734355329,14079722356409208167690328173112140842814443727162569530573684350,56619460395195062516302436698469081144400234556562925970653386402593228685439,13328651712124776194957560464144288363017496229410568038964297237560989811586,518867777288646330986236368341001594633991881355952983933055,25323624514691150323479160418786946586546321340444697151242625,33492392299159357567909785973646463160938906695246049532018301,231397025219880704090251096384146951791511546922372,56002387929744527984279187930970061623361150,28407677654100742275482187153395935228151260162497739028812523439882367,455906968881833116456881276337476452191883643046873181754764619237589890,12021494082284463177061514439427373162951346552222119743584568246399,12505493587503103302781502699327911441808015728630516777345,4196390236368334884708932870388424218050403070367596157,317417044197670693274518189873909088615477314948,1515318181413884373743181039717843309525302910,8103605706942459012697823364366792173982628545250296020041855,29199499049228233725927567842497721398779123809536611063071618,550247929197371013714108184891206596430325993513286926463,6768408495933294211907333861376206832341782462849,73235012909869989503512729628813495535365427134078,417487787426601900428722406908796746168509269147706949759,1954533816619996370288293589239950384761901585092739970,20923373655226099761156308720244543198521424875518001279,1049854377484470677648973035853258258173006619380646273,4169084548367472679758206118183879332165128009614657180499581,597276168426943348926088510825118925358468,7791600112164604080859281644367141502590] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [12213374127554393375102,55674267612330245528318346371,10929367332328704543610207613,20625590659134548288308096,797767325396914490335920769,125775141265735680027951005566,1723239632003650978572695618290306,2748372811469693435085183,9095893546233580759235527552,12238733070233650408545167009648968321,78761904291643392000027951005566,1876050024956652516222427303071810178,618387155351942932260290942,83546289890843700420361952933676163,33220483199768536529756877616151933,4011289126479006372591206237056,57047968143093979578682766844724108362369,530640216185955980569804800000028001337214,85921364023025464915929453868188546,1568229736190782601883420549708239056220094335,139137139408468209469814309246,12128530288353708304505552331412422820995,24217399038012410877179677892193385853,1768978505430551785685728511492992,1776115390986857179584609523936480363137,30706845236582277120000000027951005566,1502876357609715432950990283179574048684343938,31305856631993638896758369124735,0,1676549358639701894995696455112889124695610458495,270523711642885503852912977598021632076714692739970,3528988641461645986684281276356173938874658591178879,1408763495862171045135684782004084533213874192769,475704606811545562391528243643689485904198096075989778432079271221690496,31305856631992212646764860243837,4182286698230666076919113283663005060,17668027465225855398165227402952801918,25406366949960018995037300326476585776612226,0,637642971848842352827370572769741933420041166094463,37442728254247931600417983895649523189239939970,44924294145074168291654943606307394500657279,311904196086651423764896797743968957818572472680833,409596316993028167643233897250430,6363100126825430812144448005512265855,49064795809957964627452824621585059185538,3161214644603342941365871568978047,345121905876552734886154656306882869821825,7785781012098558465071638728712816303427124861,70527752498565321232975299972,35813982020360631270604414,13640195579317572977874543280511,2529250560455139914126105323593357558658,23509263771500540806708756606,45517998906522361409346978157685461189506,143123665741517066432012155887744968825143167,20854864938882656079564429689473,445137937143322398188799216681344,199434825230087770774395161828996797142334341762,5536658585056359822697443201283948928,513891701437943282998228931609474,121660171557887541044817511745337033981822,2978594373438370404558060522890818909997048890243,2098542204188474915283894141,313456848862687118722499972,442148620063882440965758,91702725210265417150615123035010,499816924510769825948552236225823104,25490633031450176429639823142477660544,105337289476291336611665605948506753,63491758602599472486542089576874811049271591297,2055041507018522914871010746597503,65128314476466699978899256869762,14302066578881183550772928151679,1091674248029779471503114469761] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [7292321112817527914879,24576313330691196748929,28197782286413445021794688,7973817437151418936098943,50960039213205305796545708930,2555723410759236230152063,2064842870441524756606,33435393673081164760193,2982740602421101954334770561408,4735996392931709637808521600,32077264778156310192268899418496,6310823396833901385993047605633,15576312294609450974232871038,907102598279412174527033148546,1285785593195395284992291051306878,9085835747121182326196295071147787138,23698980593323016141265726783783038,46962160877851358791611635689489514595202,810049397645746484603008595852620038015,409626923145019872731309161939329,4100028156207870314591387261,14008557712556001422280579081069364355,6529515361443640592381989978239,547462654814712171083393967395777693254017,774042395390978421048968065,37304227857305292225798658556287,1918412510152195009423704962,173840009772701049974784027426942,10098859282634923403656729743015419924611714,359379411858436011868074851854111179393,146612844905878353595115997364969714301043329,0,24290393399847409597726206592320129,5050916932285671984584556928,144438022166441212060640825837130908032,0,3884833729595680212962508162314960766,6954016923443750504443950998724605674627,513891709492151116564453772263551,29362784359508122941621400233935233,1343868615370490568841152650509950,6687160465761702609537,481055253190779170093030015104,2064824834649783172734,142219898609646220575360,12065201825586733287572353,547733189154071867128119423,76406980492656823643571073,6965820872963166170153600,56855497564131521591843168329010479744,1962103526238111241357853312,0,503695884608913108241416141265726867669119,40694568048553564429827611787849349566989186,0,730282905277235450717146883777855615,20795327060600326614292410140886146,174359087376995448548886350196900607927091328,150534051701650463289798002179966,300686092693419720768854657877586657772675,653758486777762479197245973385898590335,58281250001295216773650671575767352451,453997679325444451551924886660034353052700498952319,0,21100514499473831146524113715371212927,3244397379977683220822050010478838658,0,114841524163278297218784120817502748543,3807479502440646049691169095294,2465383003751334072625102975,767656180499097577423746,1521882916480289757677159087998,0] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [44099951134868352,9290903998133535361,1262569581322292307394430,128521908153889175319446146,74883364184393875839,1008268554194267571072,684007884329881914475137,13190421849020168570896254,83524085287883004807512949378,54102090903181164926,6557646697218102050251179139,459811371874188058000765,2299788949271791895424,44771817695329600116718011009,189439278789427227951005822,7763679211226307368158082,273279915778174366320852893822,10161269679704084917806837171074,54838090383027085843621925257086,2710691651479210819888760923623752578,47600503983379553358943902791264320943652735,141179383979227796050357549172687233,298512812172573317534867559514497,0,1322461091257752945499930238,62655398135560627575488639,1077408823949244894399267714,13133777064838078798248640639,820212325784377907237305287041,54102062711015833469,250750993739838380017028,67399949670426967678,745996133842744139199972226,1755425763973809972674944,513843393185655260041308600988369024,0,24392910361296207741,277447006073488771,27852057005170035425151,833049966963424894,169049810307548182774914,833101712729407871,2064843193100942869376,0,82692084320417177799852415,78073681965428259910967433458382177155,464403459600717961134720,53780217119287587788776940995201,198669916543928223673389910570992000,613616481790153187064203729601152,0,31030029434678107109342216094080,45347022650923603143244548605930520150657,0,16044432960455938680674490589020287,1360122887552665064710883888104578,341347626701465772272455483775,0,6435118779306360477853861128498741632,136290875321169100314823817096350303106,0,19033050142855590066746372161406,547352534801388562519179926356395139,71917939750950047849648359068841469825810559,0,54272038159697160465186686,19597028023971472818074876019844,62064977697396064300204159,0,10517793318960795582077,1920433827291773109379,67400499288801902719,0] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [203512764007553,70115332550984321,1184242205771005823,30912666402914430,0,327136144162718336,35449335974373458560,957936987369149465216,362690651954139944354432,136556025867914873476726686080,11350581032249297305984,3771342352241790590566695296,422464648843761604207149440,4329226230030623479134077223296,311281940123152697054864704129,1056855179057132531798739096010623,207948336857115951005822,18926084420600565961163650,16823976218841277078251405438,9600000195067399822278558850,33599080218753700785408234913662,188498600996221323733857567618,1073950700840562606930515730726783,38193487256501197176143485,96697136775778795519920593601410,38574537981309649198473148106965119,4578451572553575709085443358294658,69512712344853368796983651893889,29452325587775905917456615637119,466308019796902300988047745,604320496469600294523952595328,2040295401828391995306875781761,31068599240276719281073389696,102487383965342688706687,21028369431016281183847041,189153525923021506838399,1730897865003335807,990901451687729463937,43388802269223832281775998,0,860609278577037547765630,1613254963154267571330,27852057005170035425408,44971974460432285310,55534580022738557,38464211013174402,646571575138680959,92808114365105025,1552037175749061738856319,30363827445830876798,136955834591172722302] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [18443628925336910988288000000031961089410,714676113753777357503333633645168655998,145243576684200109409403860898195758481277,37348348321732258551628800000000031961089410,778282287877863542929889482073883711471230,4138779563070590781784844827041331466595303293,1345620705569723818090634074308267338166891480450,37290695894557530991146433310022993448269872766,140739275234586445527950578922785723026553174065021,56452087066907624785094938195673807506760145572562306,2124978043567883662759937039272715325143706815790718,5638611483504021513766764500900944643803209013194227581,2735290430650982538667010108131336765498054425435074889090,4303080538224964417088872505993454437926293240142724734,263140690102525263930846389045652232033548659282307451027325,10856367719242524650118243774403214824043887521035950498678146,8713738089905552944604966824649941089941336639040085130878,1252812825578122781574759658246350270972646210892816702318411645,722986892433639796136674016340659991629335643237031642121007498626,883944453042436632467723523618858659456419535965159876766826110,79650439989044159077681027925931490384615490424763730954075645247357,53929985409248735612401595482459435096153846153846153846153899693344130,2299139522363377681048548884932651375156607895165794439533607091838,5713103079158131706795162916402982024273241004634992367238145567684132733,303356167927023706635316977134117713341346153846153846153846153899693344130,281715314691751407634993689453757213969109883285938702701867327406833278,459474843569432835571340777065593093776553584116312059632010998897801445867389,29427563761526959098457150151710407163545031886935489797007756659233303821124994,38206816613577057027693099093594292864144418630207090559956490348161780514430,41199457098245626547012911885088101268112823183606275040481426999576192423693483901,3133714758762523108722189368807848366768791616097147802364188130107454877458211177858,151642855139287339342913910302475748377789197546407427335882374566684462174797438,4097271764712136248889321130034094362409793745243565996055278815612417357409298166153085,365266212660757433122733281089042402406382386779832773080306919545391957055697187985393026,601870492047831449852025309990526245311445325061719118460247880234544586086502465150,449768254081419650175785676832705447479357089073973794873046883602713770603535889363565117309,3159187473302891038392568099001974975061402478399627259283460112467162746784155836963538044290,122183609550354585662135936531191986709364751880521756753706103117305604825861275928067710,54257291762562527125695635389162533437796741918568332875848734019314437532375761227863611175698301,455399309472365112787187735343278478414799619878751064618387670798363025310988636783006376315094402,581716165069238182337429193825005048723285583703164083907843666089212910481183135089161240190,668504091806532896715695923629871574487093657178680429363332251850967784868671297942563676443807678333,0,7848361431015198813934538364173457600177685512228769218486001722970345499507603030473916433591164653173217506202162529411,1435882044002081480528839443097101244081687617479790135236907903698234454902406782,55373152921071122696630040574367362576136387106667014086159398950811041406,583140566205811722731325297079336839983943419650907506816372816316403799086248235866178006721920112107339083954427844120533132870787,157967300138722341692886202574211778504228237537396946869097194024058584702,656925851237243172659008836410087761117010383662963227827047744165354830635906835250814,47388766657270151292412033449268295167979436447828065280011810275440140569827561131034641903600321889352752235783947329176707,210993571563294934487814707782908714478991830516207149120994288727064190,215423513413154570008207718294164746478171902650210161852084987174261238604014249148030,2365280705725004943204272624453200357724455929832650495066686629668553552589168131968354744971627267774077983163523,297243344301102740836492205147463102269726760040501705585604658560638,1321431927786634327603999169886307762360887840303561529914396510545911868494544510,17418855122459370591492536271722562018388447089430729045823242158250920559917611304579662285418057640964333929603,407741213033062744631676551909486211683008183228159457945305841278,6808446843675008632358169862136564480593096730393235617125608163439545325551230,36669933850746828015621487254807817208656968032271397248511163447702281406440483888183708307407078531,3921157142891819099832426117096371648500993926771689917488583900973347927207542398,22321665682960530937168861959944838888678742952899896394198592618110,7165390063883084885841207969248206486083586436652195261797498772473342530744820334995039618179,2896244009558750488253586638305508147824928519612529122611386158372284890750,81742507088518125866010542203233598619416851835378751189909118,85791478357336297288600567153748221533425573957489718865866292918989994197999957555315843,514887823921555235198436840734090673870530866520864296980684231315390078,53742608210728550865227180935495448328556395377806354251390,1027125832872966251061447723568594292547042838957279999583581795692494000205064602755,415951998715142195176796899186186856815185277297302044142074953342,35333733208894510759518199143431757124291993026198339198,326178821505109298175449426183662204451641282922009999999999999999709955982467,5779402266840207315951576750011399838912506268598543245737598,1327474932453637231090274696296734338826539369068854910,68718910308585057143634035744283049744467599999999999999709905650819,1787970189414982474584590495584894188790289191996762455678,278685916201503966943126679376304819383895686782,541932289141771745537577458718512674041705284279633027,34335780414722361799589650230915469411036391916273278,24270208815176983688427080188182331061241030543876179459710,128267997430006428310432441615435941074984661058691,515411772933710490399867505330001653327298174,182701617254051265196643872870107630081551618994699902,909342713150678837334819382005910987042292867,473289052338854506651516156279513982008958,2900932037805879653742771838] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [18575750431873,5212853380415872,1977997963586338943,1188174046450254722,10972572200615378814,638419233609920771425412,3014611792200062,2823594925868876930,849462394227883902,1164296276855232824193,318772430547977349726336,12873354262353312644991,18505330468159102,42255150995374976,1188177344985137793,12798592046319370111,39334065526282551935,338314251800249217,31777925549170035425408,1563450730931650431,9210104436217774720,24576311636841994552192,4862599525346373143921281,16494471292212056522880,563015375387038227777159551,15360007792597993265464449,48153720683006454818540978560,873449531293506326574034682241,1488538748836787265843388186750,1330240763014204620720593601666,59600111311017163171679142015,835162261391344291381890,131501289176388100484595581,4701850784235519920560047491,26283710383337542074394113965950,67648566516561039260222339,29587800283548451667729022590,211545717548461877210434864259,170959987654296862719362231074942,441327215344451197186760013135316099,730961821577439662546346402594440952477557383361227685759,29176221837114984587201475609474,66368913085958386492375003193254510977,196169810512186554454213506,33605107427302493388183722688895,3048603628450645393744692354,27436413538414886059480447513148334985026175104,4571217097581961522772092730606845823,2046065262521011402014747427457,5482964519746981212548347153837490818,201723346168053637627149950,442675148284275351192193,464403417791788314952320,10890157619415085851351352193,49783516704743703408078925584438743980671361,1903744288137118751633392600842368,2555723410983742760649088,6053019016262027823942353944182096771,235271150476824513846935423,833068727380574592,158445526512544576862061185,1755434280711129772819072,1895925347250005308111698509660802,2150173447381068531670440261026177,9209785513421209727,40309984482096427729795,10392377764184191,92813538908799874,75913250351916276416639,4186616368190331874935682,1755435689701917461807488,0,41514849108012204160,10485149074554494] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [80307382484861,562829711279490,267299102226743166,55370838672769921,1174088632483545472,10972566428179333505,748013686148399231,92805640463942529,52322831850014282711168,10722988968323103948671,3271407903539069,122786861537199490,1174088168627076990,1244826656579965322114,60098013796060983558015,8702687018397826941,568818495274570974594,5130477138005119582645354110,39302031499821142081405,3979526735660332880266626,513090368821303607201726078,28651180007752242372378493,39399636854797145226785162626,1599397578601235159661510270,295495650452783793983023316861,42905994677853178471785643214210,27915088204940762762529340489342,4055771098196054793623825738203005,799662922699369545906272085893088642,656268240361595307496260361196240510,71725223053925979968962322023764295549,0,16961030831784382238132893321269707907,10409125876961211385008479294836919336574,35813982020360631270604414,513891712989543037938637505594499,253123760845558599776775717039210366,47063393684429048226345825696745751683,74822923268460911383349748945747582,442148620063882440965758,16254707774895756484481877123,14286509788420152748297062285182,38419097036229701706829636428858499,3174383104522474205846109356654206,5458702037560942755454,36860369866634876913157251,13795543171600638107763965822,14862603418775451453983159792993155,67399949670426967678,12065242913064952957076611,67400118720339738494,107883447674561046107161475,833049966963424894,9209796787710362754,1555996311391525742246526590,833068727380574078,237794331086039450498,17820242858666968637079423,10390316179881598,42242781489562754,827106757840178478481278,320045831745012609,63697094068869707956352,27852051519680754647168,138781851344500260478,140015950724734,0] (by decide +kernel), ?_⟩
    refine List.forall_mem_cons.mpr ⟨h _ [691506611585,120250528072321,2709381384863614,704323130590082,9157643402838143,133145085721280896,1984519635202048641,29729826621525950591,7519386565875305906560,0,15650894479742,0,18743254156159,5213007999239042,49736425695969150,234587196730999683,2958665564914560,0,42258479595028862,0,70616865701124801408,17576680589740835456,346793599703057674994826051712,835514220576557402184384382,1027146238336524622136451,1048418868547276035423869,384393254762211815746339971,7995358050096272125257154431,0,35007021451715903357,567564097245210968049747076,14772240682222522053460866,2053111585282619768733566,0,2334619427569500288,1162149533950508669,59500282379508024451,191151888259069607550,15094851574071678,79042258866898050,50574558886300385151,321943584536362621,1008268170739587384450,263546272161791574144,525826249168542334847,0,5569676734372151679,660661215353209986,11116818391658412736639,5453035537622037577171329,92808462257454717,21300560280487729464451,598043765886612066697086,0,1648941054094099972224,10485149074554494,2709175226433663,704168511767426,1182907024638078,762106624897811330,47537650874968014975,1829419538003793329422721,140772210279765344641,0,3023673851518] (by decide +kernel), ?_⟩
    simp
end

-- Rigid continuation from a null vector of the original form

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

    {r : ℝ} {f : ℕ → ℤ} {w : ℕ → V} (hr : 0 < r) (ff : f 2 ≤ 0)
    (iw : ∀ i j,
        let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
        let t (p : ℕ) := r^p / (r+r^2+r^3)
        r*K (w i) (w j) = (f (i-j+(j-i)):ℝ)-t i*d j-t j*d i+
          t i*t j*(-1+2*(f 2:ℝ)))

include pos sym hr ff iw in
lemma projected_null (n : ℕ) (q : ℕ → ℤ) :
    let I := Finset.range (n+1)
    let B (j : ℕ) := ∑ i ∈ I, q i * f (i-j+(j-i))
    B 1 + B 2 + B 3 = 0 → (∑ j ∈ I, q j*B j) ≤ 0 →
    (∀ j, B j = 0) ∧ (∑ i ∈ I, (q i:ℝ)*r^i) = 0 := by
  intro I B o h
  let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
  let t (p : ℕ) := r^p / (r+r^2+r^3)
  let y := ∑ i ∈ I, (q i:ℝ) • w i
  let T := ∑ i ∈ I, (q i:ℝ)*t i
  let c := -1+2*(f 2:ℝ)
  have hd : ∑ i ∈ I, (q i:ℝ)*d i = 0 := by
    have h1 := congrArg (Int.cast (R := ℝ)) o
    dsimp only [B] at h1
    push_cast at h1
    simpa only [d,mul_add,Finset.sum_add_distrib] using h1
  have hw (j : ℕ) : r*K y (w j) = (B j:ℝ) - T*d j + T*t j*c := by
    rw [show (B j:ℝ) - T*d j + T*t j*c = (B j:ℝ) - T*d j -
        (∑ i ∈ I, (q i:ℝ)*d i)*t j + T*t j*c from by rw [hd,zero_mul,sub_zero]]
    dsimp only [y,B,T,c,d,t]
    simp only [map_sum, LinearMap.sum_apply, map_smul,LinearMap.smul_apply,smul_eq_mul,
      Int.cast_sum,Int.cast_mul,Finset.mul_sum, Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_left_comm,iw]
    dsimp only
    ring
  have hy : r*K y y = ((∑ j ∈ I, q j*B j : ℤ):ℝ)+T^2*c := by
    rw [show K y y = K y (∑ i ∈ I, (q i:ℝ) • w i) from rfl, map_sum]
    simp only [LinearMap.map_smul,smul_eq_mul,Finset.mul_sum]
    simp only [mul_left_comm r (↑(q _):ℝ),hw]
    have hb : ((∑ j ∈ I, q j*B j : ℤ):ℝ) = ∑ j ∈ I, (q j:ℝ)*B j := by push_cast;rfl
    rw [hb,show T^2*c = -(T*(∑ i ∈ I, (q i:ℝ)*d i))+T*(∑ i ∈ I, (q i:ℝ)*t i)*c
        from by rw [hd];dsimp [T];ring]
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hn : ((∑ j ∈ I, q j*B j:ℤ):ℝ) ≤ 0 := by exact_mod_cast h
  have hp := mul_nonneg hr.le (pos y)
  have hc : c < 0 := by
    have : (f 2:ℝ) ≤ 0 := by exact_mod_cast ff
    dsimp [c];linarith
  have ht : T = 0 := by
    by_contra ne
    linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne) hc]
  rw [ht,zero_pow (by decide : 2 ≠ 0),zero_mul, add_zero] at hy
  have hz : K y y = 0 := by
    apply (mul_eq_zero.mp (show r*K y y = 0 by linarith)).resolve_left hr.ne'
  constructor
  · intro j
    have a := hw j
    rw [gram_zero pos sym _ _ hz,ht] at a
    have : (B j:ℝ) = 0 := by simpa using a.symm
    exact_mod_cast this
  · dsimp only [T,t] at ht
    simp only [← mul_div_assoc,← Finset.sum_div] at ht
    exact (div_eq_zero_iff.mp ht).resolve_right (by positivity)
end

lemma read_prefix {b : ℕ → ℤ} {k : ℕ} {l : List ℤ}
    (hit : ((List.range k).map fun i => b (i+1)) = l) :
    k = l.length ∧ ∀ i < l.length, l[i]?.getD 0 = b (i+1) := by
  subst l
  constructor
  · simp
  intro i hi
  rw [List.getElem?_map,List.getElem?_range (by simpa using hi)]
  rfl

lemma read_coeff {b f : ℕ → ℤ} (h0 : f 0 = 1) (h1 : f 1 = -1)
    (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2)) {k : ℕ} {l : List ℤ}
    (hit : ((List.range k).map fun i => b (i+1)) = l)
    (g : ℕ → ℤ) (hg : g 0 = 1 ∧ g 1 = -1 ∧
      ((List.range l.length).all fun i =>
        decide (l[i]?.getD 0 = 2*g (i+1)-g i-g (i+2))) = true) :
    ∀ i ≤ l.length+1, f i = g i := by
  obtain ⟨a,c,d⟩ := hg
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at d
  have h := (read_prefix hit).2
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    match i with
    | 0 => exact h0.trans a.symm
    | 1 => exact h1.trans c.symm
    | i+2 =>
      have hh : i < l.length := by omega
      linarith [bf i,h i hh,d i hh, ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)]

lemma cert_sum (a : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) = ((List.range n).map a).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih]
                 simp

lemma fraction_obstruction {n : ℕ} (q g f : ℕ → ℤ) (k : ℕ)
    (pre : ∀ i ≤ n, f i = g i)
    (all : ∀ j, ∑ i ∈ Finset.range (n+1), q i*f (i+j) = 0)
    (chk : q n ≠ 0 ∧
      ((List.range k).all fun j =>
        decide (((List.range (n+1)).map fun i => q i*g (i+(j+1))).sum = 0)) = true ∧
      (((List.range n).map fun i => q i*g (i+(k+1))).sum) % q n ≠ 0) : False := by
  obtain ⟨hq,hc,hb⟩ := chk
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq, ←cert_sum] at hc hb
  have hit (j : ℕ) (hj : j ≤ k) : ∀ i ≤ n+j, f i = g i := by
    induction j with
    | zero => exact pre
    | succ j ih =>
      intro i hi
      by_cases hlo : i ≤ n+j
      · exact ih (by omega) i hlo
      have a := all (j+1)
      have b := hc j hj
      rw [Finset.sum_range_succ] at a b
      have eq : (∑ i ∈ Finset.range n, q i*f (i+(j+1))) =
          (∑ i ∈ Finset.range n, q i*g (i+(j+1))) := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        have := Finset.mem_range.mp hv
        rw [ih (by omega) _ (by omega)]
      rw [eq] at a
      rw [show i = n+(j+1) by omega]
      exact mul_left_cancel₀ hq (by linarith)
  have e : (∑ i ∈ Finset.range n, q i*g (i+(k+1))) = -q n*f (n+(k+1)) := by
    have a := all (k+1)
    rw [Finset.sum_range_succ] at a
    rw [neg_mul, ←eq_neg_of_add_eq_zero_left a]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have := Finset.mem_range.mp hi
    rw [hit k le_rfl _ (by omega)]
  apply hb
  rw [e]
  exact Int.dvd_iff_emod_eq_zero.mp ⟨-f (n+(k+1)),by ring⟩

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

    {r : ℝ} {f : ℕ → ℤ} {w : ℕ → V} (hr : 0 < r) (ff : f 2 ≤ 0)
    (iw : ∀ i j,
        let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
        let t (p : ℕ) := r^p / (r+r^2+r^3)
        r*K (w i) (w j) = (f (i-j+(j-i)):ℝ)-t i*d j-t j*d i+
          t i*t j*(-1+2*(f 2:ℝ)))
    {b : ℕ → ℤ} (h0 : f 0 = 1) (h1 : f 1 = -1)
    (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))

include pos sym hr ff iw h0 h1 bf in
lemma rigid_prefix {k : ℕ} {l : List ℤ}
    (hit : ((List.range k).map fun i => b (i+1)) = l)
    (Q G : List ℤ) (t : ℕ) :
    let n := l.length+1
    let g (i : ℕ) := G[i]?.getD 0
    let q (i : ℕ) := Q[i]?.getD 0
    let h (i : ℕ) := q (n-i)
    let J := List.range (n+1)
    (3 ≤ n ∧ (g 0 = 1 ∧ g 1 = -1 ∧
        ((List.range l.length).all fun i =>
          decide (l[i]?.getD 0 = 2*g (i+1)-g i-g (i+2))) = true) ∧
      (J.all fun j => decide ((J.map fun i => q i*g (i-j+(j-i))).sum = 0)) = true) →
    (if t = 0 then (∑ i ∈ Finset.range (n+1), (q i:ℝ)*r^i) ≠ 0 else
      h n ≠ 0 ∧
      ((List.range (t-1)).all fun j =>
        decide (((List.range (n+1)).map fun i => h i*g (i+(j+1))).sum = 0)) = true ∧
      (((List.range n).map fun i => h i*g (i+(t-1+1))).sum) % h n ≠ 0) → False := by
  intro n g q h J hc hs
  obtain ⟨n3,hg,hq⟩ := hc
  have pre : ∀ i ≤ n, f i = g i := read_coeff h0 h1 bf hit g hg
  simp only [J,List.all_eq_true,List.mem_range,decide_eq_true_eq,←cert_sum] at hq
  have v (j : ℕ) (hj : j ≤ n) :
      ∑ i ∈ Finset.range (n+1), q i*f (i-j+(j-i)) = 0 := by
    rw [← hq j (by omega)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have := Finset.mem_range.mp hi
    rw [pre _ (by omega)]
  obtain ⟨all,num⟩ := projected_null pos sym hr ff iw n q
    (by dsimp only;rw [v 1 (by omega),v 2 (by omega),v 3 n3];decide)
    (by dsimp only;rw [Finset.sum_eq_zero]
        intro i hi;rw [v i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),mul_zero])
  split at hs
  · exact hs num
  apply fraction_obstruction h g f (t-1) pre _ hs
  intro j
  have a := all (n+j)
  dsimp only at a
  rw [←Finset.sum_range_reflect] at a
  rw [←a]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have := Finset.mem_range.mp hi
  dsimp only [h]
  rw [Nat.add_sub_cancel,show n-i-(n+j)+(n+j-(n-i)) = i+j by omega]
end

lemma strict_lehmer {σ ρ : ℝ} (hs : 1 < σ) (hr : σ < ρ) (hz : aeval ρ lehmer = 0) :
    let r := σ⁻¹
    r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0 := by
  intro r he
  have ps : 0 < σ := by linarith
  have pr : 0 < ρ := by linarith
  have small : 2 < σ+σ⁻¹ := (trace_bounds hs hr hz).1
  have grow : σ+σ⁻¹ < ρ+ρ⁻¹ := by
    have h : 0 < (ρ-σ)*(ρ*σ-1) := mul_pos (by linarith) (by nlinarith)
    field_simp
    linarith
  have ev (v : ℝ) (hv : 0 < v) (z : v^10+v^9-v^7-v^6-v^5-v^4-v^3+v+1 = 0) :
      let x := v+v⁻¹-2
      x^5+11*x^4+43*x^3+69*x^2+36*x-1=0 := by
    intro x
    apply (mul_eq_zero.mp (show v^5*(x^5+11*x^4+43*x^3+69*x^2+36*x-1)=0 from ?_)).resolve_left (by positivity)
    dsimp [x]
    field_simp
    linear_combination z
  unfold lehmer at hz
  simp only [map_add, map_sub, map_one, map_pow, aeval_X] at hz
  have ea := ev r (inv_pos.mpr ps) he
  have eb := ev ρ pr hz
  dsimp only [r] at ea
  rw [inv_inv, add_comm σ⁻¹ σ] at ea
  dsimp only at eb
  have d (i : ℕ) := pow_le_pow_left₀ (by linarith : 0 ≤ σ+σ⁻¹-2)
    (by linarith : σ+σ⁻¹-2 ≤ ρ+ρ⁻¹-2) i
  linarith [d 2, d 3, d 4, d 5]

lemma no_lehmer_0 {r : ℝ} (hr : 0 < r) (hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (12 : ℕ), ((([1,0,-1,-1,0,0,0,0,1,1,0,-1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have u : 0 < 1-r^1 := sub_pos.mpr (pow_lt_one₀ hr.le hu (by decide))
  have a : 0 < (1-r^1)*(1) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

lemma no_lehmer_1 {r : ℝ} (hr : 0 < r) (hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (13 : ℕ), ((([1,1,-1,-2,-1,0,0,0,1,2,1,-1,-1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have u : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.le hu (by decide))
  have a : 0 < (1-r^2)*(1) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

lemma no_lehmer_2 {r : ℝ} (hr : 0 < r) (_hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (17 : ℕ), ((([1,1,0,-1,-1,-1,0,0,0,0,0,-1,-1,-1,0,1,1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have a : 0 < (1+r^6) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

lemma no_lehmer_3 {r : ℝ} (hr : 0 < r) (_hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (22 : ℕ), ((([1,1,0,-1,-1,-1,-1,-1,0,1,1,1,1,0,-1,-1,-1,-1,-1,0,1,1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have a : 0 < (1+r^11) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

lemma no_lehmer_4 {r : ℝ} (hr : 0 < r) (hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (24 : ℕ), ((([1,0,-1,0,0,-1,0,0,0,1,0,-1,1,0,-1,0,0,0,1,0,0,1,0,-1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have u : 0 < 1-r^1 := sub_pos.mpr (pow_lt_one₀ hr.le hu (by decide))
  have a : 0 < (1-r^1)*(1+r^3+r^6+r^9+r^12) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

lemma no_lehmer_5 {r : ℝ} (hr : 0 < r) (hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (19 : ℕ), ((([1,1,-1,-2,-1,0,1,1,0,0,0,-1,-1,0,1,2,1,-1,-1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have u : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.le hu (by decide))
  have a : 0 < (1-r^2)*(1+r^6) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

lemma no_lehmer_6 {r : ℝ} (hr : 0 < r) (hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (23 : ℕ), ((([1,0,-1,-1,0,0,0,0,1,1,0,0,0,-1,-1,0,0,0,0,1,1,0,-1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have u : 0 < 1-r^1 := sub_pos.mpr (pow_lt_one₀ hr.le hu (by decide))
  have a : 0 < (1-r^1)*(1+r^11) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

lemma no_lehmer_7 {r : ℝ} (hr : 0 < r) (hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    (∑ i ∈ Finset.range (19 : ℕ), ((([1,0,-1,-1,0,0,0,1,1,0,-1,-1,0,0,0,1,1,0,-1] : List ℤ)[i]?.getD 0 : ℤ):ℝ)*r^i) ≠ 0 := by
  have u : 0 < 1-r^1 := sub_pos.mpr (pow_lt_one₀ hr.le hu (by decide))
  have a : 0 < (1-r^1)*(1+r^7) := by positivity
  intro hz
  apply mul_ne_zero he a.ne'
  norm_num [Finset.sum_range_succ] at hz
  linear_combination hz

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

    {r : ℝ} {f : ℕ → ℤ} {w : ℕ → V} (hr : 0 < r) (ff : f 2 ≤ 0)
    (iw : ∀ i j,
        let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
        let t (p : ℕ) := r^p / (r+r^2+r^3)
        r*K (w i) (w j) = (f (i-j+(j-i)):ℝ)-t i*d j-t j*d i+
          t i*t j*(-1+2*(f 2:ℝ)))
    {b : ℕ → ℤ} (h0 : f 0 = 1) (h1 : f 1 = -1)
    (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))

include pos sym hr ff iw h0 h1 bf in
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
lemma exclude_short (hu : r < 1) (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0) :
    ∀ l ∈ ([[3,2,1,0,-1,-1,-1,-1,-1,0,1,2,3,4,4,4,4,4],[3,2,1,1,1,2,3,4,4,4,4,4,4,4],[3,2,1,1,1,2,3,4,4,4,4,5,6,8,10,12,13,14],[3,2,1,1,2,3,4,4,4,4,4,4],[3,2,1,1,2,3,4,4,4,4,4,5,6,7],[3,2,1,1,2,3,4,5,5,5],[3,2,2,3,4,4,4,4,4,5],[3,2,2,3,4,4,4,5,6,7,8,9],[3,3,3,3,3,3,3,4,4,5,6,7,8,9,10,12,13,14],[3,3,3,3,3,3,4,4,5,6,7,8,9,11,12,13],[3,3,3,3,3,4,4,5,6,7,8,10,11,12],[3,3,3,3,3,4,4,5,6,7,8,10,11,13,15,17,20,24,28,33],[3,3,3,3,4,4,5,6,6,7,7],[3,3,4,4,4,5,6,6,7,9],[-3,1,1,-2,2,-1,0,1,-1,0],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-1,0,0],[-3,2,-2,2,-2,2,-1,1,-2,2,-1],[-3,2,-2,2,-1,0,1,-1,1,-2],[-3,2,-1,0,1,-2,2,-2,2,-2,2,-1,1,0,-1],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,0,0],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,0,-1,2,-2,3,-2,2],[-3,2,-1,0,1,-1,1,-1,1,-1,2,-2,2,-1,1,1,-1,2,-1,2,0,1],[-3,2,-1,0,1,-1,1,-1,1,0,0,0,0,0,1,-1,1,-1],[-3,2,-1,0,1,-1,1,-1,1,0,0,1,-2,3,-3],[-3,2,-1,0,1,-1,1,-1,2,-2,3,-3],[-3,2,-1,0,1,-1,1,0,-1,2,-2,3,-2,2,-1,1,1],[-3,2,-1,0,1,-1,1,0,0,0,0,0],[-3,2,-1,0,1,-1,2,-2,2,-2],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,2,-2,2],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,-1,2,-1,1,1],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,0,1,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,1,-1,2],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,1,-1,3,-2,3,-1,3,-1],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,1,-1,2],[-3,2,-1,1,-1,1,0,0,1,-1,2,-2],[-3,2,-1,1,-1,2,-2,2,-1,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,1,0,1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,-1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,0,0,2],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,3,-2,3,-1],[-3,2,-1,1,-1,2,-2,2,0,-1],[-3,2,-1,1,-1,2,-2,3,-3,3,-1],[-3,2,-1,1,0,-1,3,-3,3,-2],[-3,3,-2,2,-1,2,-1,2,-1,2,0]] : List (List ℤ)), ∀ k : ℕ, ((List.range k).map fun i => b (i+1)) = l → False := by
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [3,-4,-3,3,5,0,-8,-2,7,6,-6,-7,2,8,0,-5,-3,3,4,-3] [1,-1,-6,-13,-21,-29,-36,-42,-47,-51,-54,-57,-61,-67,-76,-89,-106,-127,-152,-181] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [3,-6,5,-3,0,3,-5,4,-4,5,-3,0,3,-5,6,-3] [1,-1,-6,-13,-21,-30,-40,-52,-67,-86,-109,-136,-167,-202,-241,-284] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-5,5,-2,-3,7,-7,3,2,-5,5,-2,-3,7,-7,3,2,-5,5,-2] [1,-1,-6,-13,-21,-30,-40,-52,-67,-86,-109,-136,-167,-203,-245,-295,-355,-427,-512,-611,-725,-856] 3 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [3,-4,-1,3,0,-3,1,-1,3,0,-3,1,4,-3] [1,-1,-6,-13,-21,-30,-41,-55,-73,-95,-121,-151,-185,-223] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [3,-6,2,5,-6,0,3,-2,2,-3,0,6,-5,-2,6,-3] [1,-1,-6,-13,-21,-30,-41,-55,-73,-95,-121,-151,-185,-224,-269,-321] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [4,-6,-3,10,-4,-8,8,4,-10,3,6,-4] [1,-1,-6,-13,-21,-30,-41,-55,-73,-96,-124,-157] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-1,-2,1,-1,-2,2,1,-1,2,1,-2] [1,-1,-6,-13,-22,-34,-50,-70,-94,-122,-154,-191] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [3,-7,5,2,-7,3,4,-4,-3,7,-2,-5,7,-3] [1,-1,-6,-13,-22,-34,-50,-70,-94,-123,-158,-200,-250,-309] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-3,0,1,0,0,0,0,-1,2,-2,1,0,0,0,0,-1,0,3,-2] [1,-1,-6,-14,-25,-39,-56,-76,-99,-126,-157,-193,-235,-284,-341,-407,-483,-571,-672,-787,-918,-1067] 3 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-3,0,1,0,0,0,-1,2,-2,1,0,0,0,-1,0,3,-2] [1,-1,-6,-14,-25,-39,-56,-76,-100,-128,-161,-200,-246,-300,-363,-437,-523,-622,-736,-867] 3 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-3,0,1,0,0,-1,2,-2,1,0,0,-1,0,3,-2] [1,-1,-6,-14,-25,-39,-56,-77,-102,-132,-168,-211,-262,-323,-395,-479,-577,-691] 3 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-5,5,-4,3,0,-3,4,-4,3,-2,2,-3,4,-4,3,0,-3,4,-5,5,-2] [1,-1,-6,-14,-25,-39,-56,-77,-102,-132,-168,-211,-262,-323,-395,-480,-580,-697,-834,-995,-1184,-1406] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [4,-5,1,-2,1,0,0,0,-1,2,-1,5,-4] [1,-1,-6,-14,-25,-39,-57,-79,-106,-139,-178,-224,-277] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,0,-1,-1,0,0,0,0,1,1,0,-1] [1,-1,-6,-14,-26,-42,-62,-87,-118,-155,-199,-252] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_0 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,0,-1,-1,0,0,0,0,1,1,0,-1] [1,-1,0,0,-1,0,-1,-1,-1,-2,-2,-2] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_0 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [4,-1,2,0,-2,0,-2,0,-2,0,-2,0,-2,0,-2,0,2,-1,4] [1,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,-1,-1,-1] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,1,-1,-2,-1,0,0,0,1,2,1,-1,-1] [1,-1,0,-1,0,-1,0,-1,-1,-2,-1,-2,-2] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_1 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,0,-2,-1,-1,-1,1,1,1,2,0,-2] [1,-1,0,-1,0,-1,-1,-1,-2,-2,-3,-2] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,1,0,-1,-1,-1,0,0,0,0,0,-1,-1,-1,0,1,1] [1,-1,0,-1,-1,-1,-2,-1,-2,-1,-2,-1,-2,-2,-3,-4,-4] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_2 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [5,0,-3,-4,1,-3,0,1,3,-2,1,0,1,-2,3,1,0,-3,1,-4,-3,0,5] [1,-1,0,-1,-1,-1,-2,-2,-3,-3,-4,-4,-5,-5,-6,-6,-7,-7,-8,-8,-9,-10,-11] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,1,0,-1,-1,-1,-1,-1,0,1,1,1,1,0,-1,-1,-1,-1,-1,0,1,1] [1,-1,0,-1,-1,-1,-2,-2,-3,-3,-4,-4,-5,-5,-6,-7,-7,-9,-9,-12,-13,-16] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_3 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,0,-1,0,0,-1,0,0,0,1,0,-1,1,0,-1,0,0,0,1,0,0,1,0,-1] [1,-1,0,-1,-1,-1,-2,-2,-3,-3,-4,-4,-6,-6,-8,-9,-11,-14,-16,-20,-23,-28,-33,-39] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_4 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,1,-3,-3,2,3,-1,-3,0,1,-1,0,3,1,-3,-2,3,3,-1,-2] [1,-1,0,-1,-1,-1,-2,-2,-3,-3,-4,-5,-6,-7,-8,-9,-11,-12,-14,-15] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,0,-1,-2,-1,0,1,1,0,-1,-1,0,1,2,1,0,-2] [1,-1,0,-1,-1,-1,-2,-2,-3,-3,-4,-5,-6,-8,-8,-11,-11] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-3,1,0,-1,0,2,-2,0,1,0,-1,3,-2] [1,-1,0,-1,-1,-1,-2,-2,-3,-3,-5,-5,-8,-8] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,1,-1,-2,-1,0,1,1,0,0,0,-1,-1,0,1,2,1,-1,-1] [1,-1,0,-1,-1,-1,-2,-2,-3,-4,-4,-6,-6,-9,-10,-13,-15,-18,-22] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_5 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [3,2,-3,-4,-1,-1,-1,1,1,1,4,3,-2,-3] [1,-1,0,-1,-1,-1,-2,-2,-3,-4,-5,-6,-7,-8] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,0,-1,-1,0,0,0,0,1,1,0,-1] [1,-1,0,-1,-1,-1,-2,-2,-4,-4,-6,-6] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_0 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,3,-1,-5,-4,0,3,3,1,-1,-2,-2,-1,1,3,3,0,-4,-5,-1,3,2] [1,-1,0,-1,-1,-2,-2,-3,-3,-4,-4,-5,-5,-6,-6,-7,-7,-8,-8,-10,-10,-12,-14,-16] 3 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-1,-4,0,4,2,-3,-2,2,1,-1,-2,2,3,-2,-4,0,4,1,-2] [1,-1,0,-1,-1,-2,-2,-3,-4,-4,-6,-6,-8,-9,-11,-12,-15,-17,-20,-24,-28] 2 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-1,-2,-1,1,1,-1,1,1,0,-1,-1,1,-1,-1,1,2,1,-2] [1,-1,0,-1,-1,-2,-2,-3,-4,-4,-6,-6,-8,-9,-11,-13,-16,-19,-22] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,1,-2,-2,0,1,-1,-3,0,3,1,-1,0,2,2,-1,-2] [1,-1,0,-1,-1,-2,-2,-3,-4,-5,-6,-8,-9,-11,-13,-15,-17] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,0,-3,0,2,0,-3,-1,3,0,-3,1,3,0,-2,0,3,0,-2] [1,-1,0,-1,-1,-2,-2,-3,-4,-5,-6,-8,-9,-11,-13,-15,-18,-20,-24] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,0,-1,-1,0,0,0,0,1,1,0,0,0,-1,-1,0,0,0,0,1,1,0,-1] [1,-1,0,-1,-1,-2,-2,-3,-4,-5,-6,-8,-9,-11,-13,-16,-18,-23,-26,-32,-37,-45,-52] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_6 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [3,-1,-6,0,4,3,-1,-5,0,5,1,-3,-4,0,6,1,-3] [1,-1,0,-1,-1,-2,-2,-3,-4,-5,-6,-8,-9,-11,-14,-16,-20] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,1,-2,-4,-1,3,2,-2,-3,1,4,2,-1,-2] [1,-1,0,-1,-1,-2,-2,-3,-4,-5,-7,-8,-11,-12,-16] 2 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [4,0,-3,-3,-3,0,0,3,3,3,0,-4] [1,-1,0,-1,-1,-2,-2,-4,-4,-6,-7,-8] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-1,-2,1,0,-1,-1,2,0,-2,1,1,0,-1,2,1,-2] [1,-1,0,-1,-1,-2,-2,-4,-4,-6,-7,-9,-11,-13,-16,-19,-22] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,0,-3,-2,1,2,-1,1,2,0,-2,-1,1,-2,-1,2,3,0,-2] [1,-1,0,-1,-1,-2,-2,-4,-4,-6,-7,-9,-11,-13,-16,-19,-23,-27,-32] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,1,-2,-3,-1,1,1,1,0,-1,-1,-1,1,3,2,-1,-2] [1,-1,0,-1,-1,-2,-2,-4,-4,-6,-7,-9,-11,-14,-16,-20,-23] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,0,-3,0,1,-1,-1,1,1,0,-1,-1,1,1,-1,0,3,0,-2] [1,-1,0,-1,-1,-2,-2,-4,-4,-6,-7,-9,-11,-14,-16,-20,-24,-28,-34] 1 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,0,-1,-1,0,0,0,1,1,0,-1,-1,0,0,0,1,1,0,-1] [1,-1,0,-1,-1,-2,-2,-4,-4,-6,-7,-9,-11,-14,-16,-21,-24,-30,-35] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_7 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [2,-2,-1,1,-1,0,0,1,-1,1,2,-2] [1,-1,0,-1,-1,-2,-2,-4,-4,-6,-8,-9,-12,-14] 3 (by decide +kernel) ?_
    rw [if_neg (by decide)]
    decide +kernel
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,1,-1,-2,-1,0,0,0,1,2,1,-1,-1] [1,-1,0,-1,-1,-2,-2,-4,-4,-7,-7,-10,-12] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_1 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,0,-1,-1,0,0,0,0,1,1,0,-1] [1,-1,0,-1,-1,-2,-3,-3,-6,-6,-9,-10] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_0 hr hu he
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    refine rigid_prefix pos sym hr ff iw h0 h1 bf hit [1,1,-1,-2,-1,0,0,0,1,2,1,-1,-1] [1,-1,0,-2,-2,-4,-5,-8,-10,-14,-17,-22,-27] 0 (by decide +kernel) ?_
    rw [if_pos rfl]
    exact no_lehmer_1 hr hu he
  simp
end

-- The difference kernel for the eight unbounded families

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)

include sym h0 h1 b0 bf ip in
lemma differences {e : ℤ} (he : e*e = 1) :
    let u := fun i : ℕ => e^i*b i
    let T := fun i : ℕ => s*(u i:ℝ)-(e:ℝ)*((u (i-1+(1-i)):ℝ)+u (i+1))
    let y (i : ℕ) := (e:ℝ)^i • (v i-v (i+1))
    ∀ i k, K (y i) (y (i+k)) = T k := by
  intro u T y i k
  have ee : (e:ℝ)*(e:ℝ) = 1 := by exact_mod_cast he
  have em : (e:ℝ)^i*(e:ℝ)^(i+k) = (e:ℝ)^k := by
    rw [pow_add, ← mul_assoc, ← mul_pow,ee,one_pow,one_mul]
  have diag (i : ℕ) : K (v i) (v i) = s+2 := by
    rw [ip,Nat.sub_self,zero_add,b0,h0];push_cast;ring
  have of (i j : ℕ) : K (v i) (v (i+j)) = (b j:ℝ)+(s-2)*f j := by
    rw [ip,show i-(i+j)+(i+j-i)=j by omega]
  dsimp only [y]
  rw [K.map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,em]
  simp only [map_sub,LinearMap.sub_apply]
  cases k with
  | zero =>
    rw [Nat.add_zero, sym (v (i+1)) (v i),diag,diag,of i 1,h1]
    dsimp [T,u]
    rw [b0]
    push_cast
    linear_combination 2*(b 1:ℝ)*ee
  | succ k =>
    rw [of i (k+1), show i+(k+1)+1 = i+(k+2) by omega,of i (k+2),
      show i+(k+2)=i+1+(k+1) by omega,show i+(k+1) = i+1+k by omega,
      of (i+1) k, of (i+1) (k+1)]
    have bx : (b (k+1):ℝ) = 2*(f (k+1):ℝ)-f k-f (k+2) := by exact_mod_cast bf k
    change (e:ℝ)^(k+1)*_ = T (k+1)
    dsimp only [T,u]
    rw [show k+1-1+(1-(k+1))=k by omega]
    push_cast
    rw [pow_succ _ (k+1),pow_succ _ k]
    linear_combination (2-s)*(e:ℝ)^k*e*bx + (e:ℝ)^k*e*b (k+2)*ee

include irr in
lemma forbid_period (np : (∀ k N : ℕ, 0 < k → (∀ i, N ≤ i → b (i+k) = b i) → False)) {e : ℤ} (he : e*e = 1) :
    let u := fun i : ℕ => e^i*b i
    let T := fun i : ℕ => s*(u i:ℝ)-(e:ℝ)*((u (i-1+(1-i)):ℝ)+u (i+1))
    ∀ p > 0, (∀ i, T (i+p) = T i) → False := by
  intro u T p hp ht
  have per (i : ℕ) : u (i+p) = u i := by
    apply sub_eq_zero.mp
    apply irr (-e*(u (i+p-1+(1-(i+p)))+u (i+p+1)-u (i-1+(1-i))-u (i+1)))
    push_cast
    have a := ht i
    dsimp only [T] at a
    linarith
  apply np (p+p) 0 (by omega)
  intro i _
  have h := (per (i+p)).trans (per i)
  dsimp only [u] at h
  rw [Nat.add_assoc,pow_add,pow_add,←mul_pow,he,one_pow,mul_one] at h
  exact mul_left_cancel₀ (pow_ne_zero i (by intro hn;rw [hn] at he;norm_num at he)) h
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {y : ℕ → V} {T : ℕ → ℝ} (yt : ∀ i k, K (y i) (y (i+k)) = T k)
   (ap : ∀ p > 0, (∀ i, T (i+p) = T i) → False)

include sym yt in
lemma distance_ip (i j : ℕ) : K (y i) (y j) = T (i-j+(j-i)) := by
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add, ← yt, Nat.add_sub_of_le h]
  rw [sym, Nat.sub_eq_zero_of_le h, add_zero, ← yt, Nat.add_sub_of_le h]

include pos sym yt in
lemma force_period {e : ℝ} (he : e*e = 1)
    (j : ℕ) (h : T 0+e*T j ≤ 0) :
    ∀ i:ℕ, ∀ w, K (y (i+(j+j))) w = K (y i) w := by
  have ex (i : ℕ) (w : V) : K (y i) w + e*K (y (i+j)) w = 0 := by
    let u := y i + e • y (i+j)
    have hh : K u u = 0 := by
      have d (i : ℕ) : K (y i) (y i) = T 0 := yt i 0
      refine le_antisymm ?_ (pos u)
      dsimp only [u]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        sym (y (i+j)) (y i),d,yt i j]
      linear_combination 2*h+T 0*he
    have hz := gram_zero pos sym u w hh
    simpa only [u,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using hz
  intro i w
  rw [←Nat.add_assoc]
  linear_combination e*ex (i+j) w - ex i w - K (y (i+j+j)) w*he

include pos sym yt ap in
lemma first_strict {e : ℝ} (he : e*e = 1) {j : ℕ} (hj : 0 < j) : 0 < T 0+e*T j := by
  by_contra! h
  have g := force_period pos sym yt he j h
  apply ap (j+j) (by omega)
  intro i
  simpa only [distance_ip sym yt,Nat.sub_zero,Nat.zero_sub,Nat.add_zero] using g i (y 0)

include pos sym yt ap in
lemma second_strict {e : ℝ} (he : e*e = 1) {j : ℕ} (hj : 0 < j) :
    0 < 2*T 0-2*T 1 + e*(2*T j-T (j-1)-T (j+1)) := by
  let z (i : ℕ) := y i-y (i+1)
  let u (k : ℕ) := 2*T k-T (k-1+(1-k))-T (k+1)
  have hz (i k : ℕ) : K (z i) (z (i+k)) = u k := by
    dsimp only [z,u]
    simp only [map_sub,LinearMap.sub_apply,distance_ip sym yt]
    rw [show i-(i+k)+(i+k-i)=k by omega,
      show i-(i+k+1)+(i+k+1-i)=k+1 by omega,
      show i+1-(i+k)+(i+k-(i+1))=k-1+(1-k) by omega,
      show i+1-(i+k+1)+(i+k+1-(i+1))=k by omega]
    ring
  by_contra! h
  have h1 : u 0+e*u j ≤ 0 := by
    dsimp [u]
    rw [Nat.sub_eq_zero_of_le hj,add_zero]
    linarith
  let p := j+j
  have g : ∀ i:ℕ, ∀ w, K (z (i+p)) w = K (z i) w := force_period pos sym hz he j h1
  have step (i : ℕ) (w : V) :
      K (y (i+p)) w - K (y i) w = K (y p) w - K (y 0) w := by
    induction i with
    | zero => rw [zero_add]
    | succ i ih =>
      have a := g i w
      simp only [z, map_sub,LinearMap.sub_apply] at a
      rw [show (i+1)+p=i+p+1 by omega]
      linarith
  have b := step p (y p)
  rw [sym (y (p+p)) (y p), yt p p, show K (y p) (y p) = T 0 from yt p 0,
    show K (y 0) (y p) = T p from by simpa using yt 0 p] at b
  apply ap p (by dsimp [p];omega)
  intro i
  have q := step i (y 0)
  simp only [distance_ip sym yt,Nat.sub_zero,Nat.zero_sub,Nat.add_zero] at q
  linarith
end

-- Reflection about the first change of the tail

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {y : ℕ → V} {T : ℕ → ℝ} (yt : ∀ i k, K (y i) (y (i+k)) = T k)
   (ap : ∀ p > 0, (∀ i, T (i+p) = T i) → False)

include pos sym yt in
lemma cross_matrix {e : ℝ} (he : e*e = 1) {R : ℕ} (hr : 40 ≤ R) (q : ℕ → ℤ) :
    0 ≤ ∑ i ∈ Finset.range 21, ∑ j ∈ Finset.range 21,
      ((q i*q j:ℤ):ℝ)*(T (i-j+(j-i))+e*T (R-(i+j))) := by
  let z (i : ℕ) := y i+e • y (R-i)
  have g (i j : ℕ) (a : i < 21) (b : j < 21) :
      K (z i) (z j) = 2*(T (i-j+(j-i))+e*T (R-(i+j))) := by
    dsimp only [z]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      distance_ip sym yt]
    rw [show i-(R-j)+(R-j-i)=R-(i+j) by omega,
      show R-i-j+(j-(R-i))=R-(i+j) by omega,
      show R-i-(R-j)+(R-j-(R-i))=i-j+(j-i) by omega]
    linear_combination T (i-j+(j-i))*he
  have p := pos (∑ i ∈ Finset.range 21, (q i:ℝ) • z i)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<2 by norm_num)
  apply p.trans_eq
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Int.cast_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [g j i (Finset.mem_range.mp hj) (Finset.mem_range.mp hi), add_comm (j-i),add_comm j i]
  ring
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {y : ℕ → V} {T : ℕ → ℝ} (yt : ∀ i k, K (y i) (y (i+k)) = T k)
   (ap : ∀ p > 0, (∀ i, T (i+p) = T i) → False)

include pos sym yt ap in
lemma cross_negative {s e : ℝ} (sl : 2 < s) (su : s < 2+1321/50000) (he : e*e = 1)
    {R : ℕ} (hr : 40 ≤ R) (A B : ℕ → ℕ → ℤ)
    (hs : ∀ i ≤ 20, ∀ j ≤ 20,
      T (i-j+(j-i))+e*T (R-(i+j)) ≤ (A i j:ℝ)+(s-2)*B i j) (v : List ℤ)
    (heq : ∀ i ≤ 20, ∀ j ≤ 20, i ≠ 0 ∨ j ≠ 0 →
      T (i-j+(j-i))+e*T (R-(i+j)) = (A i j:ℝ)+(s-2)*B i j) :
    let q (i : ℕ) := v[i]?.getD 0
    let val := fun (U : ℕ → ℕ → ℤ) =>
      if v.length = 0 then U 0 0
      else if v.length = 1 then U 0 0 - U 0 1 - U 1 0 + U 1 1
      else ((List.range 21).map fun i =>
        ((List.range 21).map fun j => q i*q j*U i j).sum).sum
    (val A ≤ 0 ∧ 50000*val A+1321*val B ≤ 0 ∧
      (val A = 0 → val B = 0 → v.length ≤ 1)) → False := by
  intro q val h
  obtain ⟨hh,g⟩ := strict_affine sl su _ _ h.1 h.2.1
  by_cases z : v.length = 0
  · simp only [val,z, if_true] at hh
    have h1 := hs 0 (by decide) 0 (by decide)
    have h2 := first_strict pos sym yt ap he (show 0 < R by omega)
    norm_num at h1
    linarith
  by_cases w : v.length = 1
  · simp only [val,if_neg z,if_pos w,Int.cast_sub,Int.cast_add] at hh
    have h1 := hs 0 (by decide) 0 (by decide)
    have h2 := heq 1 (by decide) 0 (by decide) (by decide)
    have h3 := heq 0 (by decide) 1 (by decide) (by decide)
    have h4 := heq 1 (by decide) 1 (by decide) (by decide)
    have hk := second_strict pos sym yt ap (show (-e)*(-e)=1 by simpa only [neg_mul_neg] using he) (show 0 < R-1 by omega)
    rw [show R-1-1=R-2 by omega, show R-1+1=R by omega] at hk
    norm_num at h1 h2 h3 h4
    linarith
  have d : 0 ≤ (val A:ℝ)+(s-2)*val B := by
    apply (cross_matrix pos sym yt he hr q).trans
    simp only [val,if_neg z,if_neg w,←cert_sum,Int.cast_sum,Int.cast_mul,
      Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have a : i ≤ 20 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have b : j ≤ 20 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    by_cases u : i ≠ 0 ∨ j ≠ 0
    · rw [heq i a j b u]
      exact le_of_eq (by ring)
    · simp only [not_or,not_not] at u
      obtain ⟨rfl,rfl⟩ := u
      linarith [mul_le_mul_of_nonneg_left (hs 0 a 0 b) (sq_nonneg (q 0:ℝ))]
  obtain ⟨aa,bb⟩ := g (le_antisymm hh d)
  have := h.2.2 aa bb
  omega
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {y : ℕ → V} {T : ℕ → ℝ} (yt : ∀ i k, K (y i) (y (i+k)) = T k)
   (ap : ∀ p > 0, (∀ i, T (i+p) = T i) → False)
    {s : ℝ} (sl : 2 < s) (su : s < 2+1321/50000)
    {u : ℕ → ℤ} {m e : ℤ} (he : e*e = 1) 
    (hu : ∀ i, T i = s*(u i:ℝ)-(e:ℝ)*((u (i-1+(1-i)):ℝ)+u (i+1)))
    (shape : ∀ i ≤ 21, u i = max (4-(i:ℤ)) m)

include pos sym yt ap sl su he hu shape in
set_option maxHeartbeats 1000000 in
lemma cross_cut {R : ℕ} (hr : 45 ≤ R) {l : List ℤ}
    (hl : ∀ i ≤ 41, u (R-i) = l[i]?.getD m) (t : ℤ) (ht : t*t = 1)
    (x : ℤ) (v : List ℤ) :
    let w (i : ℕ) := max (4-(i:ℤ)) m
    let a (i : ℕ) := (x::l)[i]?.getD m
    let B (i j : ℕ) := w (i-j+(j-i)) - t*e*a (i+j+1)
    let A (i j : ℕ) := 2*B i j -
      e*(w (i-j+(j-i)-1+(1-(i-j+(j-i)))) + w (i-j+(j-i)+1)) +
      t*(a (i+j) + a (i+j+2))
    let q (i : ℕ) := v[i]?.getD 0
    let val := fun (U : ℕ → ℕ → ℤ) =>
      if v.length = 0 then U 0 0
      else if v.length = 1 then U 0 0 - U 0 1 - U 1 0 + U 1 1
      else ((List.range 21).map fun i =>
        ((List.range 21).map fun j => q i*q j*U i j).sum).sum
    (val A ≤ 0 ∧ 50000*val A+1321*val B ≤ 0 ∧
      (val A = 0 → val B = 0 → v.length ≤ 1)) → 0 < t*(u (R+1)-x) := by
  intro w a B A q val good
  have hr1 : 40 ≤ R := by omega
  have hm (i : ℕ) (hi : i ≤ 41) : a (i+1) = u (R-i) := by
    rw [hl i hi];rfl
  have hn : ((-(t:ℝ)*e)*(-(t:ℝ)*e)) = 1 := by
    have p : (t:ℝ)*t=1 := by exact_mod_cast ht
    have g : (e:ℝ)*e=1 := by exact_mod_cast he
    rw [mul_mul_mul_comm,neg_mul_neg,p,g,one_mul]
  have ee : (e:ℝ)*e=1 := by exact_mod_cast he
  have h (i j : ℕ) (hi : i ≤ 20) (hj : j ≤ 20) :
      T (i-j+(j-i)) + (-(t:ℝ)*e)*T (R-(i+j)) =
      (A i j:ℝ)+(s-2)*B i j + t*((u (R-(i+j)+1):ℝ)-a (i+j)) := by
    let k := i-j+(j-i)
    change T k + _ = _
    rw [hu,hu,shape k (by dsimp [k];omega), shape (k-1+(1-k)) (by dsimp [k];omega),
      shape (k+1) (by dsimp [k];omega),
      show R-(i+j)-1+(1-(R-(i+j)))=R-(i+j+1) by omega,
      ← hm (i+j+1) (by omega), ←hm (i+j) (by omega)]
    dsimp only [A,B,w,k]
    push_cast
    linear_combination (t:ℝ)*((a (i+j+2):ℝ)+u (R-(i+j)+1))*ee
  have go (i j : ℕ) (hi : i ≤ 20) (hj : j ≤ 20) (ne : i ≠ 0 ∨ j ≠ 0) :
      T (i-j+(j-i)) + (-(t:ℝ)*e)*T (R-(i+j)) = (A i j:ℝ)+(s-2)*B i j := by
    rw [h i j hi hj]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i+j ≠ 0)
    have f : a (i+j) = u (R-(i+j)+1) := by
      rw [hk,hm k (by omega),show R-k.succ+1=R-k by omega]
    rw [f,sub_self,mul_zero,add_zero]
  by_contra! bad
  refine cross_negative pos sym yt ap sl su hn hr1 A B ?_ v (fun i hi j hj => go i j hi hj) good
  intro i hi j hj
  by_cases a0 : i ≠ 0 ∨ j ≠ 0
  · exact (go i j hi hj a0).le
  simp only [not_or,not_not] at a0
  obtain ⟨rfl,rfl⟩ := a0
  rw [h 0 0 hi hj]
  apply add_le_of_nonpos_right
  rw [show a (0+0) = x from rfl, show R-(0+0)+1=R+1 by omega]
  exact_mod_cast bad
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {y : ℕ → V} {T : ℕ → ℝ} (yt : ∀ i k, K (y i) (y (i+k)) = T k)
   (ap : ∀ p > 0, (∀ i, T (i+p) = T i) → False)
    {s : ℝ} (sl : 2 < s) (su : s < 2+1321/50000)
    {u : ℕ → ℤ} {m e : ℤ} (he : e*e = 1) 
    (hu : ∀ i, T i = s*(u i:ℝ)-(e:ℝ)*((u (i-1+(1-i)):ℝ)+u (i+1)))
    (shape : ∀ i ≤ 21, u i = max (4-(i:ℤ)) m)

include pos sym yt ap sl su he hu shape in
set_option maxHeartbeats 1200000 in
lemma cross_tree (code : List (ℤ × List ℤ × ℤ × List ℤ)) :
    let test := fun (l : List ℤ) (t x : ℤ) (v : List ℤ) =>
      let w (i : ℕ) := max (4-(i:ℤ)) m
      let a (i : ℕ) := (x::l)[i]?.getD m
      let B (i j : ℕ) := w (i-j+(j-i)) - t*e*a (i+j+1)
      let A (i j : ℕ) := 2*B i j -
        e*(w (i-j+(j-i)-1+(1-(i-j+(j-i)))) + w (i-j+(j-i)+1)) +
        t*(a (i+j) + a (i+j+2))
      let q (i : ℕ) := v[i]?.getD 0
      let val := fun (U : ℕ → ℕ → ℤ) =>
        if v.length = 0 then U 0 0
        else if v.length = 1 then U 0 0 - U 0 1 - U 1 0 + U 1 1
        else ((List.range 21).map fun i =>
          ((List.range 21).map fun j => q i*q j*U i j).sum).sum
      (val A ≤ 0 ∧ 50000*val A+1321*val B ≤ 0 ∧
        (val A = 0 → val B = 0 → v.length ≤ 1))
    let one := fun (st : List (List ℤ)) (c : ℤ × List ℤ × ℤ × List ℤ) =>
      match st with
      | [] => []
      | l::s =>
        let (a,p,b,q) := c
        if test l 1 a p ∧ test l (-1) b q then
          let r := (List.range (b-a-1).toNat).map fun i : ℕ => a+1+(i:ℤ)
          let v := r.filter fun z => decide (l ≠ [] ∨ z ≠ m)
          (v.map fun z => z::l) ++ s
        else l::s
    (code.foldl one [[]]).isEmpty = true →
    ∀ R ≥ 45, (∀ i ≤ 41, u (R-i) = m) → u (R+1) = m := by
  intro test one ok R hR hp
  by_contra ne
  let atHead (l : List ℤ) := ∃ j ≥ 45, (∀ i ≤ 41, u (j-i) = l[i]?.getD m) ∧
      (l ≠ [] ∨ u (j+1) ≠ m)
  let live (st : List (List ℤ)) := ∃ l ∈ st, atHead l
  have step (st : List (List ℤ)) (c : ℤ × List ℤ × ℤ × List ℤ) (h : live st) : live (one st c) := by
    obtain ⟨l,hl,a⟩ := h
    cases st with
    | nil => simp at hl
    | cons k st =>
      rcases c with ⟨lo,p,hi,q⟩
      dsimp only [one]
      split
      next htest =>
        rcases List.mem_cons.mp hl with hz|hz
        · subst k
          obtain ⟨j,hj,hl,hm⟩ := a
          have h1 := cross_cut pos sym yt ap sl su he hu shape hj hl 1 (by decide) lo p htest.1
          have h2 := cross_cut pos sym yt ap sl su he hu shape hj hl (-1) (by decide) hi q htest.2
          refine ⟨u (j+1)::l,List.mem_append_left _ (List.mem_map.mpr ⟨u (j+1),?_,rfl⟩),
            j+1,by omega,?_,Or.inl (by simp)⟩
          · refine List.mem_filter.mpr ⟨?_,decide_eq_true hm⟩
            exact List.mem_map.mpr ⟨(u (j+1)-lo-1).toNat,List.mem_range.mpr (by omega),by omega⟩
          · intro i hi
            cases i with
            | zero => rfl
            | succ i =>
              rw [Nat.add_sub_add_right, hl i (by omega)]
              rfl
        exact ⟨l,List.mem_append_right _ hz,a⟩
      exact ⟨l,hl,a⟩
  have steps (cl : List (ℤ × List ℤ × ℤ × List ℤ)) (st : List (List ℤ)) (h : live st) :
      live (cl.foldl one st) := by
    induction cl generalizing st with
    | nil => exact h
    | cons c cl ih => exact ih _ (step st c h)
  have start : live [[]] := by
    refine ⟨[],List.mem_singleton_self _,R,hR,?_,Or.inr ne⟩
    intro i hi
    simp [hp i hi]
  obtain ⟨l,h,_⟩ := steps code _ start
  rw [List.isEmpty_iff.mp ok] at h
  contradiction
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {y : ℕ → V} {T : ℕ → ℝ} (yt : ∀ i k, K (y i) (y (i+k)) = T k)
   (ap : ∀ p > 0, (∀ i, T (i+p) = T i) → False)
    {s : ℝ} (sl : 2 < s) (su : s < 2+1321/50000)
    {u : ℕ → ℤ} {m e : ℤ} (he : e*e = 1) 
    (hu : ∀ i, T i = s*(u i:ℝ)-(e:ℝ)*((u (i-1+(1-i)):ℝ)+u (i+1)))
    (shape : ∀ i ≤ 21, u i = max (4-(i:ℤ)) m)

include pos sym yt ap sl su he hu shape in
lemma flat_forever (code : List (ℤ × List ℤ × ℤ × List ℤ)) :
    let test := fun (l : List ℤ) (t x : ℤ) (v : List ℤ) =>
      let w (i : ℕ) := max (4-(i:ℤ)) m
      let a (i : ℕ) := (x::l)[i]?.getD m
      let B (i j : ℕ) := w (i-j+(j-i)) - t*e*a (i+j+1)
      let A (i j : ℕ) := 2*B i j -
        e*(w (i-j+(j-i)-1+(1-(i-j+(j-i)))) + w (i-j+(j-i)+1)) +
        t*(a (i+j) + a (i+j+2))
      let q (i : ℕ) := v[i]?.getD 0
      let val := fun (U : ℕ → ℕ → ℤ) =>
        if v.length = 0 then U 0 0
        else if v.length = 1 then U 0 0 - U 0 1 - U 1 0 + U 1 1
        else ((List.range 21).map fun i =>
          ((List.range 21).map fun j => q i*q j*U i j).sum).sum
      (val A ≤ 0 ∧ 50000*val A+1321*val B ≤ 0 ∧
        (val A = 0 → val B = 0 → v.length ≤ 1))
    let one := fun (st : List (List ℤ)) (c : ℤ × List ℤ × ℤ × List ℤ) =>
      match st with
      | [] => []
      | l::s =>
        let (a,p,b,q) := c
        if test l 1 a p ∧ test l (-1) b q then
          let r := (List.range (b-a-1).toNat).map fun i : ℕ => a+1+(i:ℤ)
          let v := r.filter fun z => decide (l ≠ [] ∨ z ≠ m)
          (v.map fun z => z::l) ++ s
        else l::s
    (code.foldl one [[]]).isEmpty = true →
    (∀ i, 4 ≤ i → i ≤ 45 → u i = m) → ∀ i ≥ 4, u i = m := by
  intro test one ok hf i
  have ext := cross_tree pos sym yt ap sl su he hu shape code ok
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i ≤ 45
    · exact hf i hi h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    apply ext j (by omega)
    intro k hk
    exact ih _ (by omega) (by omega)
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
   (np : (∀ k N : ℕ, 0 < k → (∀ i, N ≤ i → b (i+k) = b i) → False))
include pos sym ip h0 h1 b0 bf sl su irr np in
lemma plateau_test {k : ℕ} {l : List ℤ}
    (hit : ((List.range k).map fun i => b (i+1)) = l)
    (e m : ℤ) (he : e*e = 1) (hm : m ≤ 4) (hg : 0 ≤ m)
    (code : List (ℤ × List ℤ × ℤ × List ℤ)) :
    let test := fun (l : List ℤ) (t x : ℤ) (v : List ℤ) =>
      let w (i : ℕ) := max (4-(i:ℤ)) m
      let a (i : ℕ) := (x::l)[i]?.getD m
      let B (i j : ℕ) := w (i-j+(j-i)) - t*e*a (i+j+1)
      let A (i j : ℕ) := 2*B i j -
        e*(w (i-j+(j-i)-1+(1-(i-j+(j-i)))) + w (i-j+(j-i)+1)) +
        t*(a (i+j) + a (i+j+2))
      let q (i : ℕ) := v[i]?.getD 0
      let val := fun (U : ℕ → ℕ → ℤ) =>
        if v.length = 0 then U 0 0
        else if v.length = 1 then U 0 0 - U 0 1 - U 1 0 + U 1 1
        else ((List.range 21).map fun i =>
          ((List.range 21).map fun j => q i*q j*U i j).sum).sum
      (val A ≤ 0 ∧ 50000*val A+1321*val B ≤ 0 ∧
        (val A = 0 → val B = 0 → v.length ≤ 1))
    let one := fun (st : List (List ℤ)) (c : ℤ × List ℤ × ℤ × List ℤ) =>
      match st with
      | [] => []
      | l::s =>
        let (a,p,b,q) := c
        if test l 1 a p ∧ test l (-1) b q then
          let r := (List.range (b-a-1).toNat).map fun i : ℕ => a+1+(i:ℤ)
          let v := r.filter fun z => decide (l ≠ [] ∨ z ≠ m)
          (v.map fun z => z::l) ++ s
        else l::s
    (l.length = 45 ∧ ((List.range 45).all fun i =>
      decide (e^(i+1)*l[i]?.getD 0 = max (4-((i+1:ℕ):ℤ)) m)) = true) →
    (code.foldl one [[]]).isEmpty = true → False := by
  intro test one chk ok
  let u := fun i : ℕ => e^i*b i
  let T := fun i : ℕ => s*(u i:ℝ)-(e:ℝ)*((u (i-1+(1-i)):ℝ)+u (i+1))
  let y (i : ℕ) := (e:ℝ)^i • (v i-v (i+1))
  have yt : ∀ i j, K (y i) (y (i+j)) = T j := differences sym h0 h1 b0 bf ip he
  have ap : ∀ p > 0, (∀ i, T (i+p) = T i) → False := forbid_period irr np he
  obtain ⟨len,hc⟩ := chk
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  have sh (i : ℕ) (hi : i ≤ 45) : u i = max (4-(i:ℤ)) m := by
    cases i with
    | zero => simp [u,b0,hm]
    | succ i =>
      have h := hc i (by omega)
      rw [(read_prefix hit).2 i (by omega)] at h
      exact h
  have sh0 : ∀ i ≤ 21, u i = max (4-(i:ℤ)) m := fun i h => sh i (by omega)
  have ex := flat_forever pos sym yt ap sl su he (fun _ => rfl) sh0 code ok
  have keep : ∀ i ≥ 4, u i = m := ex fun i h1 h2 => (sh i h2).trans (max_eq_right (by omega))
  apply np 2 4 (by decide)
  intro i hi
  have h := (keep (i+2) (by omega)).trans (keep i hi).symm
  dsimp only [u] at h
  rw [pow_add,pow_two,he,mul_one] at h
  exact mul_left_cancel₀ (pow_ne_zero i (by intro hn;rw [hn] at he;norm_num at he)) h
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
   (np : (∀ k N : ℕ, 0 < k → (∀ i, N ≤ i → b (i+k) = b i) → False))
include pos sym ip h0 h1 b0 bf sl su irr np in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
lemma exclude_flat :
    ∀ l ∈ ([[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2],[-3,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1],[-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3]] : List (List ℤ)), ∀ k : ℕ, ((List.range k).map fun i => b (i+1)) = l → False := by
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (1) 0 (by decide) (by decide) (by decide)
      [(-2,[2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],2,[2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (-3,[7,4,0,0,4,3,0,0,3,2,0,0,2,1,0,0,1,0,0,0,0],-1,[3,-2,0,0,2,-1,0,0,1,-1,0,0,1,0,0,0,0,0,0,0,0]),
       (-4,[7,0,4,0,4,0,3,0,3,0,2,0,2,0,1,0,1,0,0,0,0],-2,[3,0,-2,0,2,0,-1,0,1,0,-1,0,1,0,0,0,0,0,0,0,0]),
       (-5,[7,0,0,4,4,0,0,3,3,0,0,2,2,0,0,1,1,0,0,0,0],-3,[3,0,0,-2,2,0,0,-1,1,0,0,-1,1,0,0,0,0,0,0,0,0]),
       (-4,[6,-2,-2,-2,9,-2,-2,-2,7,-2,-2,-2,5,-1,-1,-1,3,-1,-1,-1,2],-3,[]),
       (1,[3,-2,0,0,2,-1,0,0,1,-1,0,0,1,0,0,0,0,0,0,0,0],3,[7,4,0,0,4,3,0,0,3,2,0,0,2,1,0,0,1,0,0,0,0]),
       (2,[3,0,-2,0,2,0,-1,0,1,0,-1,0,1,0,0,0,0,0,0,0,0],4,[7,0,4,0,4,0,3,0,3,0,2,0,2,0,1,0,1,0,0,0,0]),
       (3,[3,0,0,-2,2,0,0,-1,1,0,0,-1,1,0,0,0,0,0,0,0,0],5,[7,0,0,4,4,0,0,3,3,0,0,2,2,0,0,1,1,0,0,0,0]),
       (3,[],4,[6,-2,-2,-2,9,-2,-2,-2,7,-2,-2,-2,5,-1,-1,-1,3,-1,-1,-1,2])] (by decide +kernel) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (1) 1 (by decide) (by decide) (by decide)
      [(-1,[2,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],3,[2,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (-2,[5,3,0,3,2,0,2,1,0,1,1,0,1,0,0,0,0,0,0,0,0],0,[3,-2,0,2,-1,0,1,-1,0,1,0,0,0,0,0,0,0,0,0,0,0]),
       (-3,[5,0,3,3,0,2,2,0,1,1,0,1,1,0,0,0,0,0,0,0,0],-1,[3,0,-2,2,0,-1,1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0]),
       (-2,[5,-2,-2,7,-2,-2,5,-2,-2,4,-1,-1,3,-1,-1,2,-1,-1,1,0,0],0,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (0,[1],1,[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[3,-2,0,2,-1,0,1,-1,0,1,0,0,0,0,0,0,0,0,0,0,0],4,[13,7,-3,8,4,-5,5,2,-5,3,0,-5,2,0,-4,1,-1,-3,0,-1,-2]),
       (3,[3,0,-2,2,0,-1,1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0],5,[5,-3,3,3,-3,2,2,-3,1,1,-2,0,1,-2,0,0,-1,0,0,-1,0]),
       (3,[],4,[5,-3,-3,8,-3,-3,6,-3,-3,5,-2,-2,3,-2,-2,2,-1,-1,1,-1,-1])] (by decide +kernel) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (1) 2 (by decide) (by decide) (by decide)
      [(0,[2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],4,[2,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (-1,[3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],1,[3,-2,2,-1,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (0,[5,0,8,0,6,0,5,0,4,0,3,0,2,0,1,0,1,0,1,0,0],2,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[1],3,[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (3,[3,-2,2,-1,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],5,[14,8,8,4,4,1,2,-1,0,-3,-2,-3,-3,-3,-3,-3,-3,-3,-3,-2,-2]),
       (3,[],4,[4,-4,6,-4,5,-4,4,-3,3,-3,2,-2,1,-2,1,-2,1,-1,0,-1,0])] (by decide +kernel) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (1) 3 (by decide) (by decide) (by decide)
      [(1,[2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],5,[2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[3,5,4,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0],4,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (3,[1],4,[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (3,[],5,[3,3,2,1,0,0,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,0,0]),
       (3,[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],4,[4,7,8,6,4,2,1,0,-1,-2,-2,-3,-3,-3,-3,-3,-3,-2,-2,-2,-1])] (by decide +kernel) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (-1) 2 (by decide) (by decide) (by decide)
      [(0,[10,-14,14,-12,9,-6,3,-2,1,0,-1,0,-1,0,-1,0,0,0,0,0,0],4,[4,-5,5,-4,3,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (-1,[15,-11,5,-2,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,-1,0,-1],2,[3,-6,8,-8,7,-6,5,-4,3,-2,1,0,0,0,0,0,0,0,0,0,0]),
       (0,[19,-3,1,-2,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,-2],2,[2,-4,3,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (1,[8,-12,17,-13,9,-6,3,-1,0,0,-1,1,-1,0,-1,0,-1,0,-1,0,-1],2,[1]),
       (2,[4,-12,21,-27,30,-32,32,-31,29,-26,23,-20,17,-14,11,-8,6,-4,2,-1,0],3,[2,-3,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[6,-12,15,-15,14,-12,9,-7,5,-3,2,-1,0,0,-1,1,-1,0,0,0,0],5,[2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (1,[2,-3,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],2,[4,-12,21,-27,31,-32,32,-31,29,-26,23,-20,17,-14,11,-8,6,-4,2,-1,0]),
       (2,[2,-4,3,-2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],3,[])] (by decide +kernel) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (-1) 0 (by decide) (by decide) (by decide)
      [(-2,[8,-12,6,-2,5,-7,2,1,1,-3,0,2,0,-1,-1,2,0,-1,0,1,0],2,[8,-12,6,-2,5,-7,2,1,1,-3,0,2,0,-1,-1,2,0,-1,0,1,0]),
       (-3,[3,-3,0,1,1,-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],0,[6,-12,10,-6,7,-9,6,-2,2,-4,2,1,0,-1,0,1,-1,0,0,1,-1]),
       (-4,[6,-3,-2,0,3,-1,-2,0,1,0,-1,0,1,0,-1,0,0,0,0,0,0],-2,[7,-12,5,2,2,-6,1,3,0,-3,0,3,0,-2,0,2,0,-1,0,1,-1]),
       (-5,[2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],-3,[7,-8,-2,3,6,-6,-2,3,3,-4,-2,3,2,-2,-2,2,1,-1,-1,1,0]),
       (-3,[],-2,[4,-5,1,-2,3,-1,-1,0,1,0,-1,0,1,0,-1,0,0,0,0,0,0]),
       (-2,[7,-20,28,-26,25,-30,31,-26,22,-23,22,-16,12,-12,11,-7,4,-4,4,-2,0],-1,[13,-20,4,6,5,-11,-1,8,1,-6,-2,7,0,-4,-2,5,-1,-2,-1,3,-2]),
       (0,[6,-12,10,-6,7,-9,6,-2,2,-4,2,1,0,-1,0,1,-1,0,0,1,-1],3,[3,-3,0,1,1,-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (1,[13,-20,4,6,5,-11,-1,8,1,-6,-2,7,0,-4,-2,5,-1,-2,-1,3,-2],2,[7,-20,28,-26,25,-30,31,-26,22,-23,22,-16,12,-12,11,-7,4,-4,4,-2,0]),
       (2,[7,-12,5,2,2,-6,1,3,0,-3,0,3,0,-2,0,2,0,-1,0,1,-1],4,[6,-3,-2,0,3,-1,-2,0,1,0,-1,0,1,0,-1,0,0,0,0,0,0]),
       (3,[7,-8,-2,3,6,-6,-2,3,3,-4,-2,3,2,-2,-2,2,1,-1,-1,1,0],5,[2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[4,-5,1,-2,3,-1,-1,0,1,0,-1,0,1,0,-1,0,0,0,0,0,0],3,[])] (by decide +kernel) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (-1) 1 (by decide) (by decide) (by decide)
      [(-1,[6,-10,7,-1,-2,1,2,-3,1,0,-1,0,1,-1,0,0,0,0,0,0,0],3,[6,-9,6,-1,-2,1,2,-2,1,0,-1,0,1,-1,0,0,0,0,0,0,0]),
       (-2,[4,-4,1,1,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],0,[25,-64,73,-44,6,7,10,-33,38,-21,0,7,3,-15,17,-8,-1,3,0,-2,2]),
       (-3,[10,-6,0,1,0,-2,1,-1,-1,0,0,-1,0,0,0,0,0,0,0,0,-1],-1,[5,-9,5,2,-4,2,2,-4,2,1,-2,1,1,-1,0,1,-1,0,0,0,0]),
       (-2,[8,-8,7,-1,-4,3,0,-3,2,0,-2,1,0,-1,0,0,-1,0,0,0,-1],0,[4,-5,1,1,0,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (-1,[6,-11,8,1,-3,-2,7,-7,2,2,-2,-1,3,-3,0,1,-1,0,1,-1,0],0,[1]),
       (2,[24,-62,71,-43,6,7,9,-32,37,-20,0,6,3,-15,16,-8,-1,3,0,-2,1],4,[3,-3,1,1,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (3,[5,-10,6,2,-5,2,2,-4,2,1,-2,1,1,-2,1,1,-1,0,0,0,0],5,[2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[4,-5,1,1,0,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],3,[])] (by decide +kernel) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨?_,?_⟩
  · intro k hit
    exact plateau_test pos sym h0 h1 b0 bf ip sl su irr np hit (-1) 3 (by decide) (by decide) (by decide)
      [(1,[16,-9,4,-3,1,-1,0,-1,0,-1,0,-1,0,-1,-1,0,-1,0,-1,0,-1],5,[2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[18,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],4,[3,-5,4,-3,2,-2,1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0]),
       (2,[10,3,3,-3,1,-2,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,-1],3,[1]),
       (2,[6,-9,7,-5,4,-3,2,-2,1,-1,1,-1,0,0,0,0,0,0,0,0,0],3,[])] (by decide +kernel) (by decide +kernel)
  simp
end

-- Exclusion of both boundary values

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
    (np : (∀ k N : ℕ, 0 < k → (∀ i, N ≤ i → b (i+k) = b i) → False))

include pos sym h0 h1 b0 bf ip sl su irr np in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
lemma edge_impossible {r : ℝ} {w : ℕ → V} (hr : 0 < r) (hu : r < 1)
    (he : r^10+r^9-r^7-r^6-r^5-r^4-r^3+r+1 ≠ 0)
    (iw : ∀ i j,
        let d (p : ℕ) := (f (p-1+(1-p)):ℝ) + (f (p-2+(2-p)):ℝ) + (f (p-3+(3-p)):ℝ)
        let t (p : ℕ) := r^p / (r+r^2+r^3)
        r*K (w i) (w j) = (f (i-j+(j-i)):ℝ)-t i*d j-t j*d i+
          t i*t j*(-1+2*(f 2:ℝ))) (ha : b 1 = 3 ∨ b 1 = -3) : False := by
  have ff : f 2 ≤ 0 := by have := bf 0;norm_num at this;omega
  obtain ⟨k,hk⟩ := edge_coverage pos sym h0 h1 b0 bf ip sl su irr ha
  have cases : ∀ l ∈ ([[3,2,1,0,-1,-1,-1,-1,-1,0,1,2,3,4,4,4,4,4],[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,1,1,1,2,3,4,4,4,4,4,4,4],[3,2,1,1,1,2,3,4,4,4,4,5,6,8,10,12,13,14],[3,2,1,1,2,3,4,4,4,4,4,4],[3,2,1,1,2,3,4,4,4,4,4,5,6,7],[3,2,1,1,2,3,4,5,5,5],[3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,3,4,4,4,4,4,5],[3,2,2,3,4,4,4,5,6,7,8,9],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,4,4,5,6,7,8,9,10,12,13,14],[3,3,3,3,3,3,4,4,5,6,7,8,9,11,12,13],[3,3,3,3,3,4,4,5,6,7,8,10,11,12],[3,3,3,3,3,4,4,5,6,7,8,10,11,13,15,17,20,24,28,33],[3,3,3,3,4,4,5,6,6,7,7],[3,3,4,4,4,5,6,6,7,9],[-3,1,1,-2,2,-1,0,1,-1,0],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-1,0,0],[-3,2,-2,2,-2,2,-1,1,-2,2,-1],[-3,2,-2,2,-1,0,1,-1,1,-2],[-3,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-3,2,-1,0,1,-2,2,-2,2,-2,2,-1,1,0,-1],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,0,0],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,0,-1,2,-2,3,-2,2],[-3,2,-1,0,1,-1,1,-1,1,-1,2,-2,2,-1,1,1,-1,2,-1,2,0,1],[-3,2,-1,0,1,-1,1,-1,1,0,0,0,0,0,1,-1,1,-1],[-3,2,-1,0,1,-1,1,-1,1,0,0,1,-2,3,-3],[-3,2,-1,0,1,-1,1,-1,2,-2,3,-3],[-3,2,-1,0,1,-1,1,0,-1,2,-2,3,-2,2,-1,1,1],[-3,2,-1,0,1,-1,1,0,0,0,0,0],[-3,2,-1,0,1,-1,2,-2,2,-2],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,2,-2,2],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,-1,2,-1,1,1],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,0,1,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,1,-1,2],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,1,-1,3,-2,3,-1,3,-1],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,1,-1,2],[-3,2,-1,1,-1,1,0,0,1,-1,2,-2],[-3,2,-1,1,-1,2,-2,2,-1,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,1,0,1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,-1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,0,0,2],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,3,-2,3,-1],[-3,2,-1,1,-1,2,-2,2,0,-1],[-3,2,-1,1,-1,2,-2,3,-3,3,-1],[-3,2,-1,1,0,-1,3,-3,3,-2],[-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3],[-3,3,-2,2,-1,2,-1,2,-1,2,0]] : List (List ℤ)),
      l ∈ ([[3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2],[-3,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1],[-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3]] : List (List ℤ)) ∨ l ∈ ([[3,2,1,0,-1,-1,-1,-1,-1,0,1,2,3,4,4,4,4,4],[3,2,1,1,1,2,3,4,4,4,4,4,4,4],[3,2,1,1,1,2,3,4,4,4,4,5,6,8,10,12,13,14],[3,2,1,1,2,3,4,4,4,4,4,4],[3,2,1,1,2,3,4,4,4,4,4,5,6,7],[3,2,1,1,2,3,4,5,5,5],[3,2,2,3,4,4,4,4,4,5],[3,2,2,3,4,4,4,5,6,7,8,9],[3,3,3,3,3,3,3,4,4,5,6,7,8,9,10,12,13,14],[3,3,3,3,3,3,4,4,5,6,7,8,9,11,12,13],[3,3,3,3,3,4,4,5,6,7,8,10,11,12],[3,3,3,3,3,4,4,5,6,7,8,10,11,13,15,17,20,24,28,33],[3,3,3,3,4,4,5,6,6,7,7],[3,3,4,4,4,5,6,6,7,9],[-3,1,1,-2,2,-1,0,1,-1,0],[-3,2,-2,2,-2,2,-2,2,-2,2,-2,2,-2,2,-1,0,0],[-3,2,-2,2,-2,2,-1,1,-2,2,-1],[-3,2,-2,2,-1,0,1,-1,1,-2],[-3,2,-1,0,1,-2,2,-2,2,-2,2,-1,1,0,-1],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,0,0],[-3,2,-1,0,1,-1,1,-1,1,-1,1,-1,1,0,-1,2,-2,3,-2,2],[-3,2,-1,0,1,-1,1,-1,1,-1,2,-2,2,-1,1,1,-1,2,-1,2,0,1],[-3,2,-1,0,1,-1,1,-1,1,0,0,0,0,0,1,-1,1,-1],[-3,2,-1,0,1,-1,1,-1,1,0,0,1,-2,3,-3],[-3,2,-1,0,1,-1,1,-1,2,-2,3,-3],[-3,2,-1,0,1,-1,1,0,-1,2,-2,3,-2,2,-1,1,1],[-3,2,-1,0,1,-1,1,0,0,0,0,0],[-3,2,-1,0,1,-1,2,-2,2,-2],[-3,2,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,2,-2,2],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,-1,2,-1,1,1],[-3,2,-1,1,-1,1,0,-1,2,-2,2,-1,1,0,1,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,0],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,0,1,-1,2],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,0,1,-1,3,-2,3,-1,3,-1],[-3,2,-1,1,-1,1,0,0,0,1,-1,1,1,-1,2],[-3,2,-1,1,-1,1,0,0,1,-1,2,-2],[-3,2,-1,1,-1,2,-2,2,-1,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,0],[-3,2,-1,1,-1,2,-2,2,-1,1,0,0,1,0,1,0,1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,-1],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,2,0,0,2],[-3,2,-1,1,-1,2,-2,2,-1,1,0,1,-1,3,-2,3,-1],[-3,2,-1,1,-1,2,-2,2,0,-1],[-3,2,-1,1,-1,2,-2,3,-3,3,-1],[-3,2,-1,1,0,-1,3,-3,3,-2],[-3,3,-2,2,-1,2,-1,2,-1,2,0]] : List (List ℤ)) := by decide +kernel
  rcases cases _ hk with hl|hl
  · exact exclude_flat pos sym h0 h1 b0 bf ip sl su irr np _ hl k rfl
  exact exclude_short pos sym hr ff iw h0 h1 bf hu he _ hl k rfl
end

-- Polynomial evaluation for the moving Pisot root

lemma bern_ops (t : ℝ) (L U : ℤ) :
    let val := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+t*v) 0
    let add := fun (p q : List ℤ) (a b : ℤ) =>
      List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
    let A := fun p => add p (0::p) L U
    let Z := fun p => add p (0::p) 1000 1000
    (∀ p q a b, val (add p q a b) = (a:ℝ)*val p + b*val q) ∧
    (∀ p, val (A p) = ((L:ℝ)+U*t)*val p) ∧
    (∀ p, val (Z p) = (1000+1000*t)*val p) := by
  intro val add A Z
  have nil : val [] = 0 := rfl
  have cons (i : ℤ) (p) : val (i::p) = i+t*val p := rfl
  have e (p q : List ℤ) (a b : ℤ) : val (add p q a b) = a*val p + b*val q := by
    induction p generalizing q with
    | nil =>
      induction q with
      | nil => rw [show add [] [] a b = [] from rfl,nil];ring
      | cons j q ih =>
        rw [show add [] (j::q) a b = (a*0+b*j)::add [] q a b from rfl,cons,cons,ih,nil]
        push_cast
        ring
    | cons i p ih =>
      cases q with
      | nil =>
        rw [show add (i::p) [] a b = (a*i+b*0)::add p [] a b from by cases p <;> rfl,cons,cons,ih,nil]
        push_cast
        ring
      | cons j q =>
        rw [show add (i::p) (j::q) a b = (a*i+b*j)::add p q a b from rfl,cons,cons,cons,ih]
        push_cast
        ring
  exact ⟨e,fun p => by dsimp only [A];rw [e,cons];push_cast;ring,
    fun p => by dsimp only [Z];rw [e,cons];push_cast;ring⟩

lemma bern_neg {t : ℝ} (ht : 0 ≤ t) {l : List ℤ}
    (hl : l ≠ [] ∧ (l.all fun i => decide (i < 0)) = true) :
    l.foldr (fun (z : ℤ) v => (z:ℝ)+t*v) 0 < 0 := by
  induction l with
  | nil => exact (hl.1 rfl).elim
  | cons i l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl
    have h : (i:ℝ) < 0 := by exact_mod_cast hl.2.1
    rw [List.foldr_cons]
    apply add_neg_of_neg_of_nonpos h
    apply mul_nonpos_of_nonneg_of_nonpos ht
    by_cases he : l = []
    · subst l; simp
    exact (ih ⟨he,hl.2.2⟩).le

set_option maxHeartbeats 1000000 in
lemma bern_step {L U : ℤ} {t a u : ℝ} (a0 : a = L+U*t) (b0 : 1000+1000*t=a*u)
    (H q : ℕ → ℤ) (c : ℕ → ℝ) (c0 : c 0 = 50000*(1+u))
    (n : ℕ) (hc : ∀ i < n, c (i+1) = u*(c i + H (i+1))) :
    let val := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+t*v) 0
    let add := fun (p q : List ℤ) (a b : ℤ) =>
      List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
    let A := fun p => add p (0::p) L U
    let Z := fun p => add p (0::p) 1000 1000
    let g := [50000*(L+1000),50000*(U+1000)]
    let z : List ℤ × List ℤ × List ℤ := ([1],g,add g [] (q 0) 0)
    let step := fun (r : List ℤ × List ℤ × List ℤ) (i : ℕ) =>
      let p := A r.1
      let h := Z (add r.2.1 p 1 (H (i+1)))
      (p,h,add (A r.2.2) h 1 (q (i+1)))
    let st := (List.range n).foldl step z
    val st.1 = a^n ∧ val st.2.1 = a^(n+1)*c n ∧
    val st.2.2 = a^(n+1)*(∑ i ∈ Finset.range (n+1), (q i:ℝ)*c i) := by
  induction n with
  | zero =>
    intro val add A Z g z step st
    obtain ⟨ep,_,_⟩ := bern_ops t L U
    change ∀ p q a b, val (add p q a b) = a*val p + b*val q at ep
    change val [1] = _ ∧ val g = _ ∧ val (add g [] (q 0) 0) = _
    have eg : val g = a*(50000*(1+u)) := by
      simp only [val,g,List.foldr_cons,List.foldr_nil]
      push_cast
      linear_combination -50000*a0+50000*b0
    rw [ep,eg,Finset.sum_range_one,c0]
    norm_num [val]
    ring
  | succ n ih =>
    obtain ⟨hz,hg,hs⟩ := ih (fun i hi => hc i (by omega))
    intro val add A Z g z step st
    let old := (List.range n).foldl step z
    have hz' : val old.1 = a^n := hz
    have hg' : val old.2.1 = a^(n+1)*c n := hg
    have hs' : val old.2.2 = a^(n+1)*(∑ i ∈ Finset.range (n+1), (q i:ℝ)*c i) := hs
    obtain ⟨ep,ea,ez⟩ := bern_ops t L U
    change ∀ p q a b, val (add p q a b) = a*val p + b*val q at ep
    change ∀ p, val (A p) = ((L:ℝ)+U*t)*val p at ea
    change ∀ p, val (Z p) = (1000+1000*t)*val p at ez
    have E : st = step old n := by
      dsimp only [st,old]
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have h1 : val st.1 = a^(n+1) := by
      rw [E]
      change val (A old.1) = _
      rw [ea,←a0,hz',pow_succ']
    have h2 : val st.2.1 = a^(n+1+1)*c (n+1) := by
      rw [E]
      change val (Z (add old.2.1 (A old.1) 1 (H (n+1)))) = _
      rw [ez,b0,ep,ea,←a0,hz',hg',hc n (by omega)]
      push_cast
      ring
    refine ⟨h1,h2,?_⟩
    have eq : st.2.2 = add (A old.2.2) st.2.1 1 (q (n+1)) := by rw [E]
    rw [eq,ep,ea,←a0,hs',h2,Finset.sum_range_succ _ (n+1)]
    push_cast
    ring

set_option maxHeartbeats 1200000 in
lemma bern_proves {L U : ℤ} {t a u : ℝ} (a0 : a = L+U*t) (b0 : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) (H q : ℕ → ℤ) (c : ℕ → ℝ)
    (c0 : c 0 = 50000*(1+u)) (n : ℕ) (hc : ∀ i < n, c (i+1) = u*(c i + H (i+1)))
    (D w j : ℤ) :
    let add := fun (p q : List ℤ) (a b : ℤ) =>
      List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
    let A := fun p => add p (0::p) L U
    let Z := fun p => add p (0::p) 1000 1000
    let g := [50000*(L+1000),50000*(U+1000)]
    let z : List ℤ × List ℤ × List ℤ := ([1],g,add g [] (q 0) 0)
    let step := fun (r : List ℤ × List ℤ × List ℤ) (i : ℕ) =>
      let p := A r.1
      let h := Z (add r.2.1 p 1 (H (i+1)))
      (p,h,add (A r.2.2) h 1 (q (i+1)))
    let st := (List.range n).foldl step z
    let P := A st.1
    let T := add P st.2.2 D (2*w)
    let N := add (A (A T)) (Z (Z T)) 1 (-1)
    let G := Z (add (A P) (Z P) 100000 (-(100000+j)))
    let answer := add N G 1 (w*w)
    (answer ≠ [] ∧ (answer.all fun i => decide (i < 0)) = true) →
    (1-u^2)*((D:ℝ)+2*w*(∑ i ∈ Finset.range (n+1), (q i:ℝ)*c i)) +
        (w:ℝ)^2 * (100000*u-(100000+(j:ℝ))*u^2) < 0 := by
  intro add A Z g z step st P T N G answer ok
  let val := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+t*v) 0
  have neg : val answer < 0 := bern_neg pt ok
  apply neg_of_mul_neg_right _ (show 0 ≤ a^(n+3) by positivity)
  apply lt_of_eq_of_lt _ neg
  obtain ⟨ep,ea,ez⟩ := bern_ops t L U
  change ∀ p q a b, val (add p q a b) = a*val p + b*val q at ep
  change ∀ p, val (A p) = ((L:ℝ)+U*t)*val p at ea
  change ∀ p, val (Z p) = (1000+1000*t)*val p at ez
  obtain ⟨p,_,y⟩ := bern_step a0 b0 H q c c0 n hc
  have pr : val P = a^(n+1) := by
    dsimp only [P];rw [ea,←a0,pow_succ',show val st.1 = a^n from p]
  have yr : val st.2.2 = a^(n+1)*(∑ i ∈ Finset.range (n+1), (q i:ℝ)*c i) := y
  dsimp only [answer,N,G,T]
  simp only [ep,ea,ez,yr,pr, ←a0,b0]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
lemma blend_cuts {L U : ℤ} {t a u s : ℝ} (a0 : a = L+U*t) (b0 : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) (sl : 2 < s) (su : s < 2+1321/50000)
    (d f q : ℕ → ℤ) (c : ℕ → ℝ) (c0 : c 0 = 1+u) (n : ℕ)
    (hc : ∀ i < n, c (i+1) = u*(c i + ((d (i+1):ℝ)+(s-2)*f (i+1))))
    (D0 D1 w : ℤ) :
    let good := fun j : ℤ =>
      let H (i : ℕ) := 50000*d i+j*f i
      let D := 50000*D0+j*D1
      let add := fun (p q : List ℤ) (a b : ℤ) =>
        List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
      let A := fun p => add p (0::p) L U
      let Z := fun p => add p (0::p) 1000 1000
      let g := [50000*(L+1000),50000*(U+1000)]
      let z : List ℤ × List ℤ × List ℤ := ([1],g,add g [] (q 0) 0)
      let step := fun (r : List ℤ × List ℤ × List ℤ) (i : ℕ) =>
        let p := A r.1
        let h := Z (add r.2.1 p 1 (H (i+1)))
        (p,h,add (A r.2.2) h 1 (q (i+1)))
      let st := (List.range n).foldl step z
      let P := A st.1
      let T := add P st.2.2 D (2*w)
      let N := add (A (A T)) (Z (Z T)) 1 (-1)
      let G := Z (add (A P) (Z P) 100000 (-(100000+j)))
      let answer := add N G 1 (w*w)
      (answer ≠ [] ∧ (answer.all fun i => decide (i < 0)) = true)
    good 0 ∧ good 1321 → (1-u^2)*((D0:ℝ)+(s-2)*D1+2*w*(∑ i ∈ Finset.range (n+1), (q i:ℝ)*c i)) +
        (w:ℝ)^2*(2*u-s*u^2) < 0 := by
  intro good ok
  let r := 50000*(s-2)
  have rl : 0 < r := mul_pos (by norm_num) (sub_pos.mpr sl)
  have rh : 0 < 1321-r := by dsimp [r];linarith
  let I := Finset.range (n+1)
  let H (j : ℤ) (i : ℕ) := 50000*d i+j*f i
  let v (j : ℤ) : ℕ → ℝ := Nat.rec (50000*(1+u)) (fun i acc => u*(acc+H j (i+1)))
  let R (j : ℤ) := ∑ i ∈ I, (q i:ℝ)*v j i
  have cut (j : ℤ) (hj : good j) :
      (1-u^2)*(50000*(D0:ℝ)+j*D1+2*w*R j) + (w:ℝ)^2*(100000*u-(100000+j)*u^2) < 0 := by
    have e := bern_proves a0 b0 pa pt (H j) q (v j) rfl n (fun _ _ => rfl)
      (50000*D0+j*D1) w j hj
    push_cast at e
    exact e
  have comb (i : ℕ) (hi : i ≤ n) :
      (1321-r)*v 0 i + r*v 1321 i = 1321*50000*c i := by
    induction i with
    | zero =>
      have e (j : ℤ) : v j 0 = 50000*(1+u) := rfl
      rw [e,e,c0];ring
    | succ i ih =>
      have e (j : ℤ) : v j (i+1) = u*(v j i+H j (i+1)) := rfl
      rw [e,e,hc i hi]
      have h := ih (by omega)
      dsimp only [H,r] at h ⊢
      push_cast
      linear_combination u*h
  have sum : (1321-r)*R 0 + r*R 1321 =
      1321*50000*∑ i ∈ I, (q i:ℝ)*c i := by
    simp only [R,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    linear_combination (q i:ℝ)*comb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have a := add_neg (mul_neg_of_pos_of_neg rh (cut 0 ok.1))
    (mul_neg_of_pos_of_neg rl (cut 1321 ok.2))
  apply neg_of_mul_neg_right _ (by norm_num : (0:ℝ) ≤ 1321*50000)
  apply lt_of_eq_of_lt _ a
  dsimp only [r] at sum ⊢
  change 1321 * 50000 * ((1-u^2)*((D0:ℝ)+(s-2)*D1+2*w*(∑ i ∈ I, (q i:ℝ)*c i)) +
        (w:ℝ)^2*(2*u-s*u^2)) = _
  push_cast
  linear_combination -2*(w:ℝ)*(1-u^2)*sum

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
    {u : ℝ} (pu : 0 < u) (us : u < 1)
    (hW : (1-u^2)*(u^2*K W W) = 2*u-s*u^2)
    (w0 : u*K (v 0) W = 1+u)
    (wi : ∀ i, K (v (i+1)) W = u*K (v i) W + ((b (i+1):ℝ)+(s-2)*f (i+1)))

include pos sym ip us pu hW in
set_option maxHeartbeats 1200000 in
lemma gram_slack {n : ℕ} (hn : 0 < n) (q : ℕ → ℤ) (y w : ℤ) :
    let I := Finset.range (n+1)
    let d (i : ℕ) := if i = n then y else b i
    let D0 := ∑ i ∈ I, ∑ j ∈ I, q i*q j*d (i-j+(j-i))
    let D1 := ∑ i ∈ I, ∑ j ∈ I, q i*q j*f (i-j+(j-i))
    let c (i : ℕ) := u*K (v i) W + if i = n then u*((y:ℝ)-b n) else 0
    (1-u^2)*((D0:ℝ)+(s-2)*D1+2*w*(∑ i ∈ Finset.range (n+1), (q i:ℝ)*c i)) +
        (w:ℝ)^2*(2*u-s*u^2) < 0 → 0 < ((q 0:ℝ)+u*w)*q n*((b n:ℝ)-y) := by
  intro I d D0 D1 c h
  let z := ∑ i ∈ I, (q i:ℝ) • v i
  have eq : K z z = ((D0+2*q 0*q n*(b n-y):ℤ):ℝ)+(s-2)*(D1:ℝ) := by
    rw [show D0+2*q 0*q n*(b n-y) = ∑ i ∈ I, ∑ j ∈ I, q i*q j*b (i-j+(j-i))
        from (shift_last n hn q b y).symm]
    dsimp only [z,D1]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,ip,Int.cast_sum,Int.cast_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring_nf
  have eg : u*K z W = (∑ i ∈ I, (q i:ℝ)*c i) + (q n:ℝ)*u*((b n:ℝ)-y) := by
    dsimp only [z,c]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
      if_pos (show n ∈ I from Finset.mem_range.mpr (by omega))]
    simp only [mul_left_comm u (↑(q _):ℝ)]
    ring_nf
    exact Finset.sum_congr rfl fun _ _ => by ring_nf
  have p := pos (z+((w:ℝ)*u) • W)
  simp only [map_add, map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sym W z] at p
  have pp : 0 < 1-u^2 := by nlinarith
  have pg := mul_nonneg pp.le p
  push_cast at eq
  apply pos_of_mul_pos_right _ pp.le
  change _ < (1-u^2)*_
  have heq : (1-u^2)*(K z z + (w:ℝ)*u*K z W + ((w:ℝ)*u*K z W +
        (w:ℝ)*u*((w:ℝ)*u*K W W))) =
      ((1-u^2)*((D0:ℝ)+(s-2)*D1+2*w*(∑ i ∈ I, (q i:ℝ)*c i)) +
        (w:ℝ)^2*(2*u-s*u^2)) + 2*((1-u^2)*(((q 0:ℝ)+u*w)*q n*((b n:ℝ)-y))) := by
    linear_combination (1-u^2)*eq + 2*(1-u^2)*(w:ℝ)*eg + (w:ℝ)^2*hW
  dsimp only [I] at heq
  linarith
end

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
    {u : ℝ} (pu : 0 < u) (us : u < 1)
    (hW : (1-u^2)*(u^2*K W W) = 2*u-s*u^2)
    (w0 : u*K (v 0) W = 1+u)
    (wi : ∀ i, K (v (i+1)) W = u*K (v i) W + ((b (i+1):ℝ)+(s-2)*f (i+1)))

include pos sym ip sl su irr pu us hW w0 wi in
set_option maxHeartbeats 1800000 in
lemma tilt {n : ℕ} (hn : 0 < n)
    (g r : ℕ → ℤ) (hg : ∀ i < n, g i = b i) (hf : ∀ i ≤ n, r i = f i)
    (q : ℕ → ℤ) (y w sign : ℤ) {L U : ℤ} {t a : ℝ}
    (a0 : a = L+U*t) (b0 : 1000+1000*t=a*u) (pa : 0 < a) (pt : 0 ≤ t) :
    let J := List.range (n+1)
    let d (i : ℕ) := if i = n then y else g i
    let D0 := (J.map fun i => (J.map fun j => q i*q j*d (i-j+(j-i))).sum).sum
    let D1 := (J.map fun i => (J.map fun j => q i*q j*r (i-j+(j-i))).sum).sum
    let good := fun j : ℤ =>
      let H (i : ℕ) := 50000*d i+j*r i
      let D := 50000*D0+j*D1
      let add := fun (p q : List ℤ) (a b : ℤ) =>
        List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
      let A := fun p => add p (0::p) L U
      let Z := fun p => add p (0::p) 1000 1000
      let g := [50000*(L+1000),50000*(U+1000)]
      let z : List ℤ × List ℤ × List ℤ := ([1],g,add g [] (q 0) 0)
      let step := fun (r : List ℤ × List ℤ × List ℤ) (i : ℕ) =>
        let p := A r.1
        let h := Z (add r.2.1 p 1 (H (i+1)))
        (p,h,add (A r.2.2) h 1 (q (i+1)))
      let st := (List.range n).foldl step z
      let P := A st.1
      let T := add P st.2.2 D (2*w)
      let N := add (A (A T)) (Z (Z T)) 1 (-1)
      let G := Z (add (A P) (Z P) 100000 (-(100000+j)))
      let answer := add N G 1 (w*w)
      (answer ≠ [] ∧ (answer.all fun i => decide (i < 0)) = true)
    (if w = 0 then
        0 < sign*q 0*q n ∧ D0 ≤ 0 ∧ 50000*D0+1321*D1 ≤ 0 ∧
        (D0 = 0 → D1 = 0 → (J.map fun i => q i*r i).sum ≠ 0)
    else
      (0 < sign*(q 0*L+1000*w)*q n ∧ 0 < sign*(q 0*U+1000*w)*q n) ∧
      good 0 ∧ good 1321) → 0 < sign*(b n-y) := by
  intro J d D0 D1 good h
  let I := Finset.range (n+1)
  let a' (i : ℕ) := if i = n then y else b i
  have dp (i : ℕ) (hi : i ≤ n) : d i = a' i := by
    dsimp only [d,a']
    split
    · rfl
    apply hg;omega
  have fe : (∑ i ∈ I, q i*f i) = (J.map fun i => q i*r i).sum := by
    dsimp only [I,J]
    rw [←cert_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hf _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have e0 : (∑ i ∈ I, ∑ j ∈ I, q i*q j*a' (i-j+(j-i))) = D0 := by
    simp only [I,D0,J,←cert_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hi
    have h' := Finset.mem_range.mp hj
    rw [dp _ (by omega)]
  have e1 : (∑ i ∈ I, ∑ j ∈ I, q i*q j*f (i-j+(j-i))) = D1 := by
    simp only [I,D1,J,←cert_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hi
    have h' := Finset.mem_range.mp hj
    rw [hf _ (by omega)]
  split at h
  next =>
    obtain ⟨hp,ha,hc,hd⟩ := h
    have pc : 0 < q 0*q n*(b n-y) := by
      apply dual_condition pos sym ip sl su irr hn
      · rw [e0]; exact ha
      · rw [e0,e1];exact hc
      · rw [e0,e1,fe]; exact hd
    have result := mul_pos hp pc
    exact pos_of_mul_pos_left (by linear_combination result :
        0 < sign*(b n-y)*(q 0*q n)^2) (sq_nonneg _)
  let c (i : ℕ) := u*K (v i) W + if i = n then u*((y:ℝ)-b n) else 0
  have c0 : c 0 = 1+u := by dsimp only [c];rw [if_neg hn.ne,w0,add_zero]
  have ci (i : ℕ) (hi : i < n) : c (i+1) = u*(c i+((d (i+1):ℝ)+(s-2)*r (i+1))) := by
    rw [dp _ hi, hf _ hi]
    dsimp only [c,a']
    rw [wi, if_neg hi.ne,add_zero]
    by_cases q : i+1 = n
    · rw [if_pos q,if_pos q]
      subst n
      ring
    rw [if_neg q,if_neg q,add_zero]
  have pc : 0 < ((q 0:ℝ)+u*w)*q n*((b n:ℝ)-y) := by
    apply gram_slack pos sym ip pu us hW hn q y w
    rw [e0,e1]
    exact blend_cuts a0 b0 pa pt sl su d r q c c0 n ci D0 D1 w h.2
  obtain ⟨l,r⟩ := h.1
  have hp : 0 < (sign:ℝ)*((q 0:ℝ)+u*w)*q n := by
    have hl : 0 < (sign:ℝ)*((q 0:ℝ)*L+1000*w)*q n := by exact_mod_cast l
    have hu : 0 < (sign:ℝ)*((q 0:ℝ)*U+1000*w)*q n := by exact_mod_cast r
    apply pos_of_mul_pos_right _ pa.le
    have hq := add_pos_of_pos_of_nonneg hl (mul_nonneg pt hu.le)
    linear_combination hq - (sign:ℝ)*(q 0:ℝ)*q n*a0 + (sign:ℝ)*w*q n*b0
  have pr : 0 < (sign:ℝ)*((b n:ℝ)-y) := by
    have result := mul_pos hp pc
    exact pos_of_mul_pos_left (by linear_combination result :
        0 < (sign:ℝ)*((b n:ℝ)-y)*(((q 0:ℝ)+u*w)*q n)^2) (sq_nonneg _)
  exact_mod_cast pr
end

-- The interval test with the extra evaluation vector

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
    {u : ℝ} (pu : 0 < u) (us : u < 1)
    (hW : (1-u^2)*(u^2*K W W) = 2*u-s*u^2)
    (w0 : u*K (v 0) W = 1+u)
    (wi : ∀ i, K (v (i+1)) W = u*K (v i) W + ((b (i+1):ℝ)+(s-2)*f (i+1)))

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma tilted_tree {t a : ℝ} (L U k : ℤ)
    (a0 : a = L+U*t) (bW : 1000+1000*t=a*u) (pa : 0 < a) (pt : 0 ≤ t)
    (code : List (List ℤ × ℤ × ℤ × List ℤ × ℤ × ℤ × List ℤ)) :
    let test := fun (l F : List ℤ) (y w sign : ℤ) (Q : List ℤ) =>
      let n := l.length+1
      let r (i : ℕ) := F[i]?.getD 0
      let g (i : ℕ) := (4::l)[i]?.getD 0
      let q (i : ℕ) := Q[i]?.getD 0
      let J := List.range (n+1)
      let d (i : ℕ) := if i = n then y else g i
      let D0 := (J.map fun i => (J.map fun j => q i*q j*d (i-j+(j-i))).sum).sum
      let D1 := (J.map fun i => (J.map fun j => q i*q j*r (i-j+(j-i))).sum).sum
      let good := fun j : ℤ =>
        let H (i : ℕ) := 50000*d i+j*r i
        let D := 50000*D0+j*D1
        let add := fun (p q : List ℤ) (a b : ℤ) =>
          List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
        let A := fun p => add p (0::p) L U
        let Z := fun p => add p (0::p) 1000 1000
        let g := [50000*(L+1000),50000*(U+1000)]
        let z : List ℤ × List ℤ × List ℤ := ([1],g,add g [] (q 0) 0)
        let step := fun (r : List ℤ × List ℤ × List ℤ) (i : ℕ) =>
          let p := A r.1
          let h := Z (add r.2.1 p 1 (H (i+1)))
          (p,h,add (A r.2.2) h 1 (q (i+1)))
        let st := (List.range n).foldl step z
        let P := A st.1
        let T := add P st.2.2 D (2*w)
        let N := add (A (A T)) (Z (Z T)) 1 (-1)
        let G := Z (add (A P) (Z P) 100000 (-(100000+j)))
        let answer := add N G 1 (w*w)
        (answer ≠ [] ∧ (answer.all fun i => decide (i < 0)) = true)
      (if w = 0 then
          0 < sign*q 0*q n ∧ D0 ≤ 0 ∧ 50000*D0+1321*D1 ≤ 0 ∧
          (D0 = 0 → D1 = 0 → (J.map fun i => q i*r i).sum ≠ 0)
      else
        (0 < sign*(q 0*L+1000*w)*q n ∧ 0 < sign*(q 0*U+1000*w)*q n) ∧
        good 0 ∧ good 1321)
    let valid := fun (l F : List ℤ) =>
      let g (i : ℕ) := F[i]?.getD 0
      g 0 = 1 ∧ g 1 = -1 ∧ ((List.range l.length).all fun i =>
        decide (l[i]?.getD 0 = 2*g (i+1)-g i-g (i+2))) = true
    let one := fun (st : List (List ℤ)) (action : List ℤ × ℤ × ℤ × List ℤ × ℤ × ℤ × List ℤ) =>
      match st with
      | [] => []
      | l::ls =>
        let (F,lo,p,P,hi,m,M) := action
        if valid l F ∧ test l F lo p 1 P ∧ test l F hi m (-1) M then
          ((List.range (hi-lo-1).toNat).map fun i : ℕ => l ++ [lo+1+(i:ℤ)]) ++ ls
        else l::ls
    (code.foldl one [[k]]).isEmpty = true → b 1 ≠ k := by
  intro test valid one checked hk
  let pref := fun n : ℕ => (List.range n).map fun i => b (i+1)
  let live := fun st : List (List ℤ) => ∃ i, pref i ∈ st
  have step (st : List (List ℤ)) (action : List ℤ × ℤ × ℤ × List ℤ × ℤ × ℤ × List ℤ) (h : live st) : live (one st action) := by
    obtain ⟨j,hj⟩ := h
    cases st with
    | nil => simp at hj
    | cons l ls =>
      rcases action with ⟨F,lo,p,P,hi,m,M⟩
      dsimp only [one]
      split
      next hit =>
        rcases List.mem_cons.mp hj with e|e
        · let r (i : ℕ) := F[i]?.getD 0
          let g (i : ℕ) := (4::l)[i]?.getD 0
          have hf : ∀ i ≤ l.length+1, r i = f i :=
            fun i hi => (read_coeff h0 h1 bf e r hit.1 i hi).symm
          have hg (i : ℕ) (hi : i < l.length+1) : g i = b i := by
            cases i with
            | zero => exact b0.symm
            | succ i => exact (read_prefix e).2 i (by omega)
          have ll := tilt pos sym ip sl su irr pu us hW w0 wi
            (Nat.succ_pos l.length) g r hg hf (fun i => P[i]?.getD 0) lo p 1 a0 bW pa pt hit.2.1
          have uu := tilt pos sym ip sl su irr pu us hW w0 wi
            (Nat.succ_pos l.length) g r hg hf (fun i => M[i]?.getD 0) hi m (-1) a0 bW pa pt hit.2.2
          have len := (read_prefix e).1
          rw [←len, Nat.succ_eq_add_one] at ll uu
          refine ⟨j+1, List.mem_append_left _ (List.mem_map.mpr ⟨(b (j+1)-lo-1).toNat,?_,?_⟩)⟩
          · exact List.mem_range.mpr (by omega)
          · rw [show lo+1+↑(b (j+1)-lo-1).toNat = b (j+1) by omega,←e]
            dsimp only [pref]
            rw [List.range_succ,List.map_append,List.map_singleton]
        exact ⟨j,List.mem_append_right _ e⟩
      exact ⟨j,hj⟩
  have steps (cl : List (List ℤ × ℤ × ℤ × List ℤ × ℤ × ℤ × List ℤ)) (st : List (List ℤ)) (h : live st) :
      live (cl.foldl one st) := by
    induction cl generalizing st with
    | nil => exact h
    | cons i cl ih => exact ih _ (step st i h)
  obtain ⟨i,hi⟩ := steps code [[k]] ⟨1,by simp [pref,hk]⟩
  rw [List.isEmpty_iff.mp checked] at hi
  contradiction
end

-- The ten certificates for the Pisot root

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
    {u : ℝ} (pu : 0 < u) (us : u < 1)
    (hW : (1-u^2)*(u^2*K W W) = 2*u-s*u^2)
    (w0 : u*K (v 0) W = 1+u)
    (wi : ∀ i, K (v (i+1)) W = u*K (v i) W + ((b (i+1):ℝ)+(s-2)*f (i+1)))

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_1618 {t a : ℝ} (a0 : a = (1618:ℝ)+1839*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ (-2) := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    1618 1839 (-2) (by push_cast; exact a0) bW pa pt
    [([1,-1,-1],-2,0,[1,1,1],0,285,[-143,-65,-23]),
     ([1,-1,-1,0],0,0,[1,1,1,1],3,14,[-7,-4,-2,-1]),
     ([1,-1,-1,0,0],0,0,[1,2,2,2,1],3,0,[2,1,0,-1,-2]),
     ([1,-1,-1,0,0,-1],-2,0,[1,2,3,3,2,1],0,0,[2,2,1,-1,-2,-2]),
     ([1,-1,-1,0,0,-1,-1],-2,0,[1,1,1,1,1,1,1],0,0,[2,3,3,0,-3,-3,-2]),
     ([1,-1,-1,0,0,-1,-1,0],1,0,[1,1,0,-1,-1,0,1,1],2,0,[2,4,5,2,-2,-5,-4,-2]),
     ([1,-1,-1,0,0,-2],-4,0,[1,0,0,0,0,1],-3,0,[2,3,1,-1,-3,-2]),
     ([1,-1,-1,0,-1],-3,0,[1,1,1,1,1],0,-29,[15,8,4,2,1]),
     ([1,-1,-1,0,-1,0],0,0,[1,1,1,1,1,1],3,0,[2,0,1,-1,0,-2]),
     ([1,-1,-1,0,-1,0,0],1,0,[1,2,3,3,3,2,1],3,0,[2,1,1,0,-1,-1,-2]),
     ([1,-1,-1,0,-1,0,0,-2],-4,0,[1,0,0,0,0,0,0,1],-3,0,[2,3,2,1,-1,-2,-3,-2]),
     ([1,-1,-1,0,-1,0,-1],-1,0,[1,0,1,0,1,0,1],1,0,[2,2,1,0,-1,-2,-2]),
     ([1,-1,-1,0,-1,0,-1,-2],-4,0,[1,0,0,0,0,0,0,1],-2,0,[2,2,3,0,0,-3,-2,-2]),
     ([1,-1,-1,0,-1,0,-1,-2,0],3,0,[1,1,0,-1,-1,-1,0,1,1],4,0,[3,0,1,1,0,-1,-1,0,-3]),
     ([1,-1,-1,0,-1,-1],-2,0,[1,1,1,1,1,1],0,119,[-64,-34,-18,-10,-5,-2]),
     ([1,-1,-1,0,-1,-1,0],0,0,[1,1,1,0,1,1,1],3,285,[-152,-82,-43,-23,-13,-6,-4]),
     ([1,-1,-1,0,-1,-1,0,0],0,0,[1,2,2,2,2,2,2,1],2,0,[3,1,0,-1,1,0,-1,-3]),
     ([1,-1,-1,0,-1,-1,0,0,-1],-2,0,[1,2,3,3,3,3,3,2,1],-1,0,[6,7,2,-2,0,2,-2,-7,-6]),
     ([1,-1,-1,0,-1,-1,0,-1],-3,0,[1,1,1,0,0,1,1,1],0,-201,[108,58,31,17,9,5,3,2]),
     ([1,-1,-1,0,-1,-1,0,-1,0],0,0,[1,1,1,1,1,1,1,1,1],2,0,[4,1,2,-1,0,1,-2,-1,-4]),
     ([1,-1,-1,0,-1,-1,0,-1,0,0],1,0,[1,2,3,3,3,3,3,3,2,1],2,0,[4,3,1,0,-1,1,0,-1,-3,-4]),
     ([1,-1,-1,0,-1,-1,0,-1,-1],-2,0,[1,1,1,1,1,1,1,1,1],0,964,[-522,-283,-153,-83,-44,-23,-13,-6,-3]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0],0,0,[1,1,1,0,0,0,0,1,1,1],3,964,[-522,-283,-153,-83,-45,-24,-13,-7,-4,-3]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,0],0,0,[2,3,3,2,2,2,2,2,3,3,2],2,0,[3,1,0,-1,1,0,-1,1,0,-1,-3]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,0,-1],-2,0,[1,2,3,3,3,3,3,3,3,3,2,1],-1,0,[4,4,1,-1,0,1,-1,0,1,-1,-4,-4]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,-1],-3,0,[1,1,1,0,0,0,0,0,1,1,1],0,-1366,[741,402,218,118,64,35,19,10,6,4,2]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,-1,0],0,0,[1,1,1,1,1,1,1,1,1,1,1,1],2,0,[4,1,1,-1,0,1,-1,0,1,-1,-1,-4]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,-1,0,0],1,0,[1,2,3,3,3,3,3,3,3,3,3,2,1],2,0,[4,3,1,0,-1,1,0,-1,1,0,-1,-3,-4]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,-1,-1],-2,0,[1,1,1,1,1,1,1,1,1,1,1,1],0,4616,[-2508,-1362,-739,-401,-217,-117,-64,-34,-18,-10,-5,-3]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,-1,-1,0],0,0,[1,1,1,0,0,0,0,0,0,0,1,1,1],2,31287,[-17009,-9246,-5023,-2728,-1480,-801,-432,-232,-122,-64,-32,-14,-5]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,-1,-1,0,0],0,0,[1,2,2,1,1,1,1,1,1,1,1,2,2,1],2,0,[3,1,0,0,1,0,-1,1,0,-1,0,0,-1,-3]),
     ([1,-1,-1,0,-1,-1,0,-1,-1,0,-1,-1,0,0,-1],-2,0,[1,2,3,3,3,3,3,3,3,3,3,3,3,2,1],-1,0,[4,4,1,-1,0,1,-1,0,1,-1,0,1,-1,-4,-4])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_2680 {t a : ℝ} (a0 : a = (2680:ℝ)+2787*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ (-2) := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    2680 2787 (-2) (by push_cast; exact a0) bW pa pt
    [([1,-1,-1],2,17,[-7,-3,-1],5,0,[1,0,-1]),
     ([1,-1,-1,-4],-2,59,[-23,-9,-3,-1],1,0,[1,1,-1,-1]),
     ([1,-1,-1,-4,-6],2,-339,[128,49,17,6,2],4,0,[1,1,0,-1,-1]),
     ([1,-1,-1,-4,-6,-11],-2,0,[1,0,-1,-1,0,1],0,0,[1,1,0,0,-1,-1]),
     ([1,-1,-1,-4,-6,-11,-15],3,-9258,[3457,1293,485,182,66,22,5],4,0,[2,2,1,0,-1,-2,-2]),
     ([1,-1,-1,-4,-7],0,0,[1,0,-1,0,1],1,0,[1,2,0,-2,-1]),
     ([1,-1,-1,-5],-2,0,[1,-1,-1,1],-1,0,[1,1,-1,-1])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_2000 {t a : ℝ} (a0 : a = (2000:ℝ)+2204*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ (-1) := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    2000 2204 (-1) (by push_cast; exact a0) bW pa pt
    [([1,-1,-2],-4,0,[1,0,1],-1,16,[-7,-3,-1]),
     ([1,-1,-2,0],1,0,[1,1,1,1],4,0,[2,-1,1,-2]),
     ([1,-1,-2,0,0],1,0,[1,1,2,1,1],3,0,[2,1,0,-1,-2]),
     ([1,-1,-2,0,0,-2],-4,0,[1,0,0,0,0,1],-1,0,[2,1,1,-1,-1,-2]),
     ([1,-1,-2,0,0,-2,-1],-1,0,[1,1,1,1,1,1,1],1,0,[2,0,1,0,-1,0,-2]),
     ([1,-1,-2,0,0,-2,-1,0],2,0,[1,0,1,0,0,1,0,1],4,0,[2,1,1,1,-1,-1,-1,-2]),
     ([1,-1,-2,0,0,-2,-1,0,-2],-2,0,[1,0,0,0,-1,0,0,0,1],-1,0,[2,2,2,1,0,-1,-2,-2,-2]),
     ([1,-1,-2,0,0,-2,-2],-2,0,[1,0,0,-1,0,0,1],-1,0,[2,3,3,0,-3,-3,-2]),
     ([1,-1,-2,0,-1],1,0,[1,-1,1,-1,1],2,0,[2,1,0,-1,-2]),
     ([1,-1,-2,-1],-1,0,[1,1,1,1],1,-59,[26,11,4,1]),
     ([1,-1,-2,-1,0],0,0,[1,1,1,1,1],3,59,[-26,-12,-5,-2,-1]),
     ([1,-1,-2,-1,0,0],1,0,[1,2,3,3,2,1],3,0,[2,1,1,-1,-1,-2]),
     ([1,-1,-2,-1,0,0,-2],-3,0,[1,1,2,2,2,1,1],-1,0,[2,2,1,0,-1,-2,-2]),
     ([1,-1,-2,-1,0,0,-2,-2],-3,0,[2,1,0,0,0,0,1,2],-1,0,[2,3,3,1,-1,-3,-3,-2]),
     ([1,-1,-2,-1,0,0,-2,-2,0],2,0,[1,1,0,-1,-1,-1,0,1,1],3,0,[2,2,3,2,0,-2,-3,-2,-2]),
     ([1,-1,-2,-1,0,-1],-2,0,[1,1,2,2,1,1],1,142,[-63,-28,-13,-6,-3,-2]),
     ([1,-1,-2,-1,0,-1,-1],-1,0,[2,3,4,5,4,3,2],2,0,[2,1,1,0,-1,0,-2]),
     ([1,-1,-2,-1,0,-1,-1,-1],-1,0,[1,1,2,2,2,2,1,1],2,0,[2,1,1,1,-1,-1,-1,-2]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1],-1,0,[2,2,3,4,3,4,3,2,2],2,0,[2,1,2,1,0,-1,-2,-1,-2]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1],-2,0,[3,2,3,1,1,1,1,3,2,3],1,0,[3,2,3,3,0,0,-3,-3,-2,-3]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,0],1,0,[2,2,3,3,2,3,2,3,3,2,2],3,0,[3,1,2,1,0,0,0,-1,-2,-1,-3]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,0,-1],-1,0,[1,1,2,2,2,2,2,2,2,2,1,1],1,0,[2,2,1,1,0,0,0,0,-1,-1,-2,-2]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,0,-1,-2],-3,0,[2,1,1,1,0,0,0,0,0,1,1,1,2],-1,0,[4,4,5,3,2,1,0,-1,-2,-3,-5,-4,-4]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,0,-1,-2,-1],-1,0,[1,1,1,1,1,1,1,1,1,1,1,1,1,1],1,0,[3,1,3,2,0,1,-1,1,-1,0,-2,-3,-1,-3]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,0,-1,-2,-1,0],1,0,[2,1,1,0,-1,0,0,0,0,0,-1,0,1,1,2],3,0,[3,3,3,4,3,1,1,0,-1,-1,-3,-4,-3,-3,-3]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,0,-1,-2,-1,0,-1],-1,0,[1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1],1,0,[3,1,2,0,0,1,-1,1,-1,1,-1,0,0,-2,-1,-3]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,0,-1,-2,-1,0,-1,-2],-2,0,[1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1],-1,0,[4,4,4,5,2,4,2,1,0,-1,-2,-4,-2,-5,-4,-4,-4]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1],-1,0,[2,1,2,1,-1,1,-1,1,2,1,2],1,0,[7,9,13,14,9,4,-2,-9,-9,-8,-6]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1,-1],-1,0,[1,1,1,1,0,0,0,0,1,1,1,1],1,0,[4,2,5,4,1,3,-3,-1,-4,-5,-2,-4]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1,-1,-1],-1,0,[2,1,2,1,0,0,-2,0,0,1,2,1,2],1,0,[6,7,9,12,7,8,3,-2,-2,-8,-7,-5,-6]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1],-1,0,[1,1,1,1,0,0,-1,-1,0,0,1,1,1,1],2,0,[2,1,2,0,0,0,-1,1,0,0,0,-2,-1,-2]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],-1,0,[2,2,3,3,1,0,-1,-2,-1,0,1,3,3,2,2],1,0,[3,1,2,1,-2,1,-2,0,2,-1,2,-1,-2,-1,-3]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],0,0,[1,1,2,2,1,1,-1,-1,-1,-1,1,1,2,2,1,1],2,0,[3,2,2,1,-1,-1,-1,-1,1,1,1,1,-1,-2,-2,-3]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2],-2,0,[1,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,1],-1,0,[2,3,3,2,0,-1,-2,-1,0,1,2,1,0,-2,-3,-3,-2]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2],-2,0,[1,0,1,0,0,0,-1,0,-1,0,0,0,1,0,1],-1,0,[3,4,5,5,3,3,1,1,1,-1,-1,-3,-3,-3,-2]),
     ([1,-1,-2,-1,0,-1,-1,-1,-1,-2],-3,0,[1,0,1,0,0,0,0,1,0,1],-2,0,[9,16,19,17,5,-5,-17,-19,-16,-9]),
     ([1,-1,-2,-1,0,-1,-1,-1,-2],-2,0,[1,0,0,0,-1,0,0,0,1],-1,0,[2,3,3,2,0,-2,-3,-3,-2]),
     ([1,-1,-2,-1,0,-1,-1,-2],-2,0,[1,0,1,0,0,1,0,1],-1,0,[3,4,3,2,-2,-3,-4,-3]),
     ([1,-1,-2,-1,0,-1,-2],-4,0,[2,1,1,1,1,1,2],-1,-572,[258,116,52,23,11,5,2]),
     ([1,-1,-2,-1,0,-1,-2,0],1,0,[1,1,1,1,1,1,1,1],3,0,[2,0,1,1,-1,-1,0,-2]),
     ([1,-1,-2,-1,0,-1,-2,0,0],1,0,[1,1,2,2,2,2,2,1,1],2,0,[4,3,0,2,0,-2,0,-3,-4]),
     ([1,-1,-2,-1,0,-1,-2,-1],-1,0,[1,1,1,1,1,1,1,1],0,-2739,[1241,562,253,113,50,21,8,2])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_3033 {t a : ℝ} (a0 : a = (3033:ℝ)+3121*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ (-1) := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    3033 3121 (-1) (by push_cast; exact a0) bW pa pt
    [([1,-1,-2],2,-35,[12,4,1],5,0,[1,0,-1]),
     ([1,-1,-2,-6],-1,84,[-28,-9,-3,-1],2,0,[1,1,-1,-1]),
     ([1,-1,-2,-6,-10],2,-1148,[380,126,41,14,4],4,0,[1,1,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17],-1,0,[1,0,-1,-1,0,1],1,0,[5,5,1,-1,-5,-5]),
     ([1,-1,-2,-6,-10,-17,-24],2,0,[2,1,-2,-2,-2,1,2],5,0,[1,0,0,0,0,0,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-34],0,0,[1,1,0,-2,-2,0,1,1],3,0,[1,1,0,0,0,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45],2,0,[1,1,0,-1,-2,-1,0,1,1],4,0,[2,1,-2,-2,0,2,2,-1,-2]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45,-59],0,0,[2,1,-1,-1,-1,-1,-1,-1,1,2],3,0,[1,1,0,-1,-1,1,1,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45,-59,-74],3,0,[1,1,0,-1,-1,0,-1,-1,0,1,1],5,0,[4,0,-3,-3,-3,0,3,3,3,0,-4]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45,-59,-74,-93],1,0,[4,3,0,-4,-5,-2,-1,-4,-2,2,5,5],3,0,[2,1,-2,-1,0,0,0,0,1,2,-1,-2]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45,-59,-74,-93,-114],3,0,[6,1,-4,-1,-2,-3,-2,-2,-1,1,-2,3,7],4,0,[20,23,-12,-34,-20,-4,-4,-5,13,35,21,-15,-17]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45,-59,-75],2,0,[2,0,-1,-1,-1,1,-1,-1,-1,0,2],4,0,[1,1,0,-1,-1,0,1,1,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45,-59,-75,-94],3,0,[1,1,-1,-2,-1,2,2,-1,-2,-1,1,1],5,0,[3,0,-1,-1,-1,1,-1,1,1,1,0,-3]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-45,-59,-75,-94,-117],3,0,[4,2,-3,-8,-5,5,9,5,-5,-8,-3,2,4],4,0,[3,2,-2,-2,-1,1,0,-1,1,2,2,-2,-3]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-46],1,0,[1,0,-1,0,0,0,-1,0,1],3,0,[1,1,0,0,0,0,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-34,-46,-60],3,0,[2,1,-3,-1,1,1,-1,-3,1,2],4,0,[4,3,2,1,-1,1,-1,-2,-3,-4]),
     ([1,-1,-2,-6,-10,-17,-24,-35],-1,0,[1,0,0,-1,-1,0,0,1],1,0,[1,1,0,0,0,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-35,-46],3,0,[2,1,-1,-1,-1,-1,-1,1,2],5,0,[1,1,1,0,0,0,-1,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-35,-46,-61],1,0,[1,1,0,-1,-1,-1,-1,0,1,1],3,0,[1,1,0,0,0,0,0,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-35,-46,-61,-78],3,0,[1,0,0,0,-1,0,-1,0,0,0,1],5,0,[1,1,0,0,0,0,0,0,0,-1,-1]),
     ([1,-1,-2,-6,-10,-17,-24,-35,-46,-61,-78,-99],2,0,[1,0,-1,0,0,0,0,0,0,-1,0,1],4,0,[3,2,2,1,0,1,-1,0,-1,-2,-2,-3]),
     ([1,-1,-2,-6,-10,-17,-24,-35,-46,-61,-78,-99,-123],5,0,[4,1,0,-2,-1,1,-3,1,-1,-2,-2,0,3],6,0,[2,1,-1,1,-1,-1,0,1,1,-1,1,-1,-2]),
     ([1,-1,-2,-6,-11],0,0,[1,0,-1,0,1],2,0,[1,1,0,-1,-1]),
     ([1,-1,-2,-6,-11,-17],3,0,[1,1,-2,-2,1,1],4,0,[2,1,0,0,-1,-2]),
     ([1,-1,-2,-7],-1,0,[1,-1,-1,1],0,0,[1,1,-1,-1])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_2414 {t a : ℝ} (a0 : a = (2414:ℝ)+2584*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ 0 := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    2414 2584 0 (by push_cast; exact a0) bW pa pt
    [([1,-1,-3],-4,0,[1,0,1],-2,22,[-8,-3,-1]),
     ([1,-1,-3,-2],-2,0,[1,1,1,1],1,-70,[26,11,3,2]),
     ([1,-1,-3,-2,0],1,0,[1,1,1,1,1],4,0,[4,-1,0,1,-4]),
     ([1,-1,-3,-2,0,0],1,0,[1,1,2,2,1,1],3,0,[4,1,1,-1,-1,-4]),
     ([1,-1,-3,-2,0,0,-2],-2,0,[1,1,2,2,2,1,1],0,0,[2,1,1,0,-1,-1,-2]),
     ([1,-1,-3,-2,0,0,-2,-3],-4,0,[1,0,0,0,0,0,0,1],-2,0,[5,5,6,2,-2,-6,-5,-5]),
     ([1,-1,-3,-2,0,0,-2,-3,-1],0,0,[1,1,1,1,1,1,1,1,1],2,0,[2,0,1,1,0,-1,-1,0,-2]),
     ([1,-1,-3,-2,0,0,-2,-3,-1,0],2,0,[1,0,1,0,0,0,0,1,0,1],3,0,[5,5,5,6,2,-2,-6,-5,-5,-5]),
     ([1,-1,-3,-2,0,-1],0,0,[1,0,1,1,0,1],3,0,[2,1,0,0,-1,-2]),
     ([1,-1,-3,-2,0,-1,-3],-4,0,[1,0,0,1,0,0,1],-1,0,[4,1,3,0,-3,-1,-4]),
     ([1,-1,-3,-2,0,-1,-3,-2],-2,0,[1,1,1,1,1,1,1,1],0,0,[2,-1,0,1,-1,0,1,-2]),
     ([1,-1,-3,-2,0,-1,-3,-2,0],2,0,[1,0,1,1,0,1,1,0,1],4,0,[2,0,0,1,0,-1,0,0,-2]),
     ([1,-1,-3,-2,0,-1,-3,-2,0,-1],1,0,[1,0,0,1,0,0,1,0,0,1],2,0,[3,3,1,1,1,-1,-1,-1,-3,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3],-3,0,[1,0,1,0,0,1,0,1],0,0,[3,1,2,2,-2,-2,-1,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1],1,0,[2,1,1,1,-1,1,1,1,2],3,0,[3,-1,2,0,0,0,-2,1,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1],1,0,[1,0,1,0,0,0,0,1,0,1],3,0,[3,1,1,1,-1,1,-1,-1,-1,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3],-2,0,[2,0,1,1,-1,1,-1,1,1,0,2],0,0,[3,1,2,0,0,0,0,0,-2,-1,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4],-4,0,[1,0,0,0,0,0,0,0,0,0,0,1],-1,0,[3,1,2,1,-1,1,-1,1,-1,-2,-1,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-2],0,0,[4,2,2,1,-1,1,-1,1,-1,1,2,2,4],2,0,[2,-1,1,0,0,0,0,0,0,0,-1,1,-2]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-2,-1],2,0,[1,0,1,0,0,0,0,0,0,0,0,1,0,1],4,0,[3,0,0,1,-1,0,0,0,0,1,-1,0,0,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-2,-1,-3],-1,0,[3,-1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1,3],1,0,[2,1,1,0,0,0,0,0,0,0,0,0,-1,-1,-2]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-2,-1,-3,-5],-4,0,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],-2,0,[2,0,1,0,-1,0,0,0,0,0,0,1,0,-1,0,-2]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-2,-1,-3,-5,-4],-1,0,[3,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1,3],1,0,[4,1,2,2,0,0,0,0,0,0,0,0,0,-2,-2,-1,-4]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-2,-1,-3,-5,-4,-3],2,0,[1,0,0,0,-1,0,0,0,0,0,0,0,0,-1,0,0,0,1],3,0,[11,4,11,5,3,2,-5,3,-4,4,-3,5,-2,-3,-5,-11,-4,-11]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-3],0,0,[3,-1,1,-1,-2,2,-2,2,-2,-1,1,-1,3],2,0,[2,1,1,1,0,0,0,0,0,-1,-1,-1,-2]),
     ([1,-1,-3,-2,0,-1,-3,-3,-1,-1,-3,-4,-3,-3],1,0,[1,0,0,0,-1,0,0,0,0,-1,0,0,0,1],2,0,[3,2,4,1,-1,-1,-4,0,-3,-3,-5,-6,-3,-4]),
     ([1,-1,-3,-2,0,-1,-3,-3,-2],0,0,[1,0,0,0,-1,0,0,0,1],3,0,[1,1,1,1,0,-1,-1,-1,-1]),
     ([1,-1,-3,-2,0,-1,-3,-3,-2,-2],0,0,[2,1,0,1,-1,-1,1,0,1,2],2,0,[3,-1,2,1,-2,2,-1,-2,1,-3]),
     ([1,-1,-3,-2,0,-1,-3,-3,-2,-2,-3],-1,0,[1,0,1,0,-1,0,-1,0,1,0,1],0,0,[5,0,-1,4,-5,0,5,-4,1,0,-5]),
     ([1,-1,-3,-2,0,-1,-3,-3,-2,-3],0,0,[1,0,0,0,-1,-1,0,0,0,1],1,0,[4,4,5,5,1,-1,-5,-5,-4,-4]),
     ([1,-1,-3,-2,0,-1,-4],-4,0,[1,0,0,0,0,0,1],-2,0,[2,2,1,0,-1,-2,-2]),
     ([1,-1,-3,-2,0,-1,-4,-4],-3,0,[2,1,-1,-1,-1,-1,1,2],-1,0,[2,0,1,1,-1,-1,0,-2]),
     ([1,-1,-3,-2,0,-1,-4,-4,-2],2,0,[1,1,0,-1,-1,-1,0,1,1],3,0,[2,0,-1,1,0,-1,1,0,-2]),
     ([1,-1,-3,-2,-1],0,0,[1,0,1,0,1],3,142,[-54,-21,-8,-3,-2]),
     ([1,-1,-3,-2,-1,-1],-1,0,[2,1,2,2,1,2],1,0,[3,-2,4,-4,2,-3]),
     ([1,-1,-3,-2,-1,-1,-1],0,0,[1,0,2,0,2,0,1],2,0,[2,0,1,0,-1,0,-2]),
     ([1,-1,-3,-2,-1,-1,-1,-2],-1,0,[2,0,2,1,1,2,0,2],1,0,[3,1,3,-1,1,-3,-1,-3]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3],-3,0,[1,0,1,0,1,0,1,0,1],-1,0,[2,0,3,0,0,0,-3,0,-2]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2],-1,0,[3,0,3,-1,1,1,-1,3,0,3],1,0,[3,0,3,1,1,-1,-1,-3,0,-3]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1],1,0,[1,0,1,0,0,0,0,0,1,0,1],3,0,[2,0,2,0,1,0,-1,0,-2,0,-2]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1,-2],-1,0,[4,-1,4,-1,1,-2,-2,1,-1,4,-1,4],1,0,[5,1,6,2,2,2,-2,-2,-2,-6,-1,-5]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1,-2,-3],-2,0,[1,0,1,0,0,0,-1,0,0,0,1,0,1],0,0,[2,0,2,0,1,0,0,0,-1,0,-2,0,-2]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1,-2,-3,-3],-1,0,[2,0,2,-1,1,-1,-1,-1,-1,1,-1,2,0,2],1,0,[5,1,6,2,2,2,-2,2,-2,-2,-2,-6,-1,-5]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1,-2,-3,-3,-3],-1,0,[1,0,1,0,0,0,-1,0,-1,0,0,0,1,0,1],1,0,[2,0,2,0,1,0,0,0,0,0,-1,0,-2,0,-2]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1,-2,-3,-3,-3,-3],-1,0,[3,-1,3,-1,1,-1,-1,-1,-1,-1,-1,1,-1,3,-1,3],1,0,[10,2,11,4,4,4,-3,2,-2,3,-4,-4,-4,-11,-2,-10]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1,-2,-3,-3,-3,-3,-3],0,0,[1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1],2,0,[2,0,2,0,1,0,0,0,0,0,0,0,-1,0,-2,0,-2]),
     ([1,-1,-3,-2,-1,-1,-1,-2,-3,-2,-1,-2,-3,-3,-3,-3,-3,-4],0,0,[1,-1,2,-2,2,-2,1,-1,0,0,-1,1,-2,2,-2,2,-1,1],1,0,[11,2,12,4,4,4,-4,3,-3,3,-3,4,-4,-4,-4,-12,-2,-11]),
     ([1,-1,-3,-2,-1,-2],-2,0,[1,0,1,1,0,1],0,681,[-262,-101,-38,-15,-5,-2]),
     ([1,-1,-3,-2,-1,-2,-2],-3,0,[2,1,2,1,2,1,2],-1,1934,[-747,-289,-110,-42,-16,-5,-2]),
     ([1,-1,-3,-2,-1,-2,-2,0],1,0,[1,1,1,1,1,1,1,1],3,0,[3,-1,1,0,0,-1,1,-3]),
     ([1,-1,-3,-2,-1,-2,-2,0,0],2,0,[1,1,2,2,2,2,2,1,1],4,0,[2,1,0,0,0,0,0,-1,-2]),
     ([1,-1,-3,-2,-1,-2,-2,0,0,-3],-3,0,[2,-1,0,0,0,0,0,0,-1,2],-2,0,[3,3,2,1,0,0,-1,-2,-3,-3])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_3325 {t a : ℝ} (a0 : a = (3325:ℝ)+3400*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ 0 := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    3325 3400 0 (by push_cast; exact a0) bW pa pt
    [([1,-1,-3],2,-42,[13,4,1],5,0,[1,0,-1]),
     ([1,-1,-3,-8],0,142,[-43,-13,-4,-1],3,0,[1,1,-1,-1]),
     ([1,-1,-3,-8,-14],1,285,[-87,-26,-6,-2,-2],4,0,[1,1,0,-1,-1]),
     ([1,-1,-3,-8,-14,-22],3,44305,[-13333,-4017,-1203,-362,-113,-27],4,0,[2,1,0,0,-1,-2]),
     ([1,-1,-3,-8,-14,-23],0,0,[1,0,-1,-1,0,1],3,0,[1,1,0,0,-1,-1]),
     ([1,-1,-3,-8,-14,-23,-33],2,0,[2,1,-2,-2,-2,1,2],5,0,[1,0,0,0,0,0,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-46],1,0,[1,1,0,-2,-2,0,1,1],4,0,[2,1,0,0,0,0,-1,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61],2,0,[1,1,0,-1,-2,-1,0,1,1],4,0,[2,1,-2,-2,0,2,2,-1,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61,-79],1,0,[2,1,-1,-1,-1,-1,-1,-1,1,2],4,0,[2,1,-1,-2,-1,1,2,1,-1,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61,-79,-99],3,0,[1,1,0,-1,-1,0,-1,-1,0,1,1],5,0,[4,0,-3,-3,-3,0,3,3,3,0,-4]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61,-79,-99,-123],2,0,[1,1,0,-1,-1,0,0,-1,-1,0,1,1],4,0,[2,0,-2,-1,0,0,0,0,1,2,0,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61,-79,-99,-123,-150],3,0,[1,0,-1,0,0,0,0,0,0,0,-1,0,1],4,0,[11,13,-7,-19,-11,-2,-2,-3,8,20,12,-9,-10]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61,-79,-100],2,0,[4,1,-2,-2,-1,1,-1,-2,-2,1,4],4,0,[2,2,-1,-4,-4,0,4,4,1,-2,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61,-79,-100,-124],4,0,[1,1,-1,-2,-1,2,2,-1,-2,-1,1,1],6,0,[2,0,-1,-1,-1,0,0,1,1,1,0,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-61,-79,-100,-124,-153],3,0,[6,0,-3,-7,-5,5,7,5,-5,-7,-3,0,6],4,0,[3,1,-4,-3,0,3,0,-3,0,3,4,-1,-3]),
     ([1,-1,-3,-8,-14,-23,-33,-46,-62],2,0,[6,-4,-5,3,1,3,-5,-4,6],3,0,[1,1,-1,-1,0,1,1,-1,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47],0,0,[1,0,0,-1,-1,0,0,1],3,0,[1,1,0,0,0,0,-1,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62],3,0,[2,1,-1,-1,-1,-1,-1,1,2],6,0,[1,0,0,0,0,0,0,0,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-81],2,0,[1,1,0,-1,-1,-1,-1,0,1,1],4,0,[1,0,-1,0,0,0,0,1,0,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-81,-103],3,0,[1,0,0,0,-1,0,-1,0,0,0,1],5,0,[1,1,-1,-1,0,0,0,1,1,-1,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-81,-103,-129],3,0,[1,0,-1,0,0,0,0,0,0,-1,0,1],5,0,[1,0,0,0,-1,0,0,1,0,0,0,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-81,-103,-129,-159],5,0,[4,-1,-2,-3,-1,2,-3,2,-1,-2,-1,1,5],6,0,[5,1,-4,0,-4,-4,0,4,4,0,4,-1,-5]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-82],1,0,[2,-1,0,-1,0,0,-1,0,-1,2],4,0,[1,1,0,0,0,0,0,0,-1,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-82,-104],4,0,[1,0,-1,0,0,0,0,0,-1,0,1],6,0,[2,-1,1,-1,0,0,0,1,-1,1,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-82,-104,-131],3,0,[1,0,0,-1,0,0,0,0,-1,0,0,1],5,0,[3,-1,-1,0,-1,1,-1,1,0,1,1,-3]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-82,-104,-131,-162],5,0,[3,0,0,0,-2,0,-2,0,-2,0,0,0,3],7,0,[4,1,-3,-3,0,0,0,0,0,3,3,-1,-4]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-82,-104,-131,-162,-199],4,0,[4,2,-1,0,0,-1,-1,-1,-1,-1,-1,-2,0,3],5,0,[3,-3,0,0,-2,2,-2,2,-2,2,0,0,3,-3]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-62,-82,-105],4,0,[1,0,-1,0,0,0,0,0,-1,0,1],5,0,[2,3,0,-2,-2,0,2,2,0,-3,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-63],3,0,[1,0,-1,0,0,0,-1,0,1],5,0,[2,2,1,0,0,0,-1,-2,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-63,-83],2,0,[3,1,-2,-2,0,0,-2,-2,1,3],5,0,[1,1,0,0,0,0,0,0,-1,-1]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-63,-83,-106],5,0,[4,3,-3,-6,-2,2,-2,-5,-1,5,4],6,0,[4,0,-4,1,3,0,-3,-1,4,0,-4]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-63,-83,-107],3,0,[3,0,-1,-1,-1,1,-1,-1,-1,0,3],5,0,[2,2,1,1,0,0,0,-1,-1,-2,-2]),
     ([1,-1,-3,-8,-14,-23,-33,-47,-63,-83,-107,-135],5,0,[1,1,-1,-1,-1,0,0,-1,0,0,1,1],6,0,[3,-1,0,1,0,2,-2,0,-1,0,1,-3]),
     ([1,-1,-3,-8,-14,-23,-34],1,0,[1,0,-1,0,-1,0,1],4,0,[1,1,0,0,0,-1,-1]),
     ([1,-1,-3,-8,-14,-23,-34,-47],3,0,[1,1,-1,-1,-1,-1,1,1],5,0,[2,1,1,1,-1,-1,-1,-2]),
     ([1,-1,-3,-8,-14,-23,-34,-47,-64],1,0,[4,-1,-1,-1,-4,-1,-1,-1,4],3,0,[2,1,-1,0,0,0,1,-1,-2]),
     ([1,-1,-3,-8,-14,-23,-34,-47,-64,-83],4,0,[2,1,-1,0,-2,-2,0,-1,1,2],6,0,[2,0,0,-1,-1,1,1,0,0,-2]),
     ([1,-1,-3,-8,-14,-23,-34,-47,-64,-83,-107],2,0,[1,0,0,-1,-1,0,0,0,0,0,1],3,0,[11,1,-9,-4,-15,0,15,4,9,-1,-11]),
     ([1,-1,-3,-8,-14,-23,-34,-48],1,0,[3,1,-2,-2,-2,-2,1,3],3,0,[3,3,2,1,-1,-2,-3,-3]),
     ([1,-1,-3,-8,-14,-23,-34,-48,-64],5,0,[3,5,1,-3,-5,-5,-2,3,3],6,0,[2,1,1,1,0,-1,-1,-1,-2]),
     ([1,-1,-3,-8,-15],1,0,[3,-1,-4,-1,3],2,0,[1,1,0,-1,-1]),
     ([1,-1,-3,-9],0,0,[1,-1,-1,1],1,0,[1,1,-1,-1])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_2850 {t a : ℝ} (a0 : a = (2850:ℝ)+3014*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ 1 := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    2850 3014 1 (by push_cast; exact a0) bW pa pt
    [([1,-1,-4],-4,0,[1,0,1],-1,-29,[9,3,1]),
     ([1,-1,-4,-4],-4,0,[1,0,0,1],-1,0,[2,-3,3,-2]),
     ([1,-1,-4,-4,-1],1,0,[1,1,1,1,1],2,0,[2,-1,0,1,-2]),
     ([1,-1,-4,-4,-2],1,0,[1,-1,2,-1,1],3,0,[2,-1,0,1,-2]),
     ([1,-1,-4,-4,-2,-2],1,0,[1,-1,1,1,-1,1],4,0,[2,0,1,-1,0,-2]),
     ([1,-1,-4,-4,-2,-2,-4],-2,0,[1,0,0,1,0,0,1],-1,0,[2,-3,3,0,-3,3,-2]),
     ([1,-1,-4,-4,-2,-2,-5],-1,0,[1,-1,1,-1,1,-1,1],1,0,[2,0,1,0,-1,0,-2]),
     ([1,-1,-4,-4,-2,-2,-5,-8],-4,0,[1,0,0,0,0,0,0,1],-1,0,[1,0,1,0,0,-1,0,-1]),
     ([1,-1,-4,-4,-2,-2,-5,-8,-8],-2,0,[1,0,0,0,-1,0,0,0,1],-1,0,[2,-2,2,-1,0,1,-2,2,-2]),
     ([1,-1,-4,-4,-2,-2,-5,-8,-9],-1,0,[1,-1,1,-1,0,-1,1,-1,1],0,0,[2,1,2,1,0,-1,-2,-1,-2]),
     ([1,-1,-4,-5],-4,0,[1,0,0,1],-2,-119,[39,13,4,1]),
     ([1,-1,-4,-5,-3],-2,0,[1,1,1,1,1],1,201,[-65,-23,-7,-1,-2]),
     ([1,-1,-4,-5,-3,0],2,0,[1,1,1,1,1,1],4,0,[3,-1,0,0,1,-3]),
     ([1,-1,-4,-5,-3,0,0],2,0,[1,0,1,1,1,0,1],4,0,[2,1,0,0,0,-1,-2]),
     ([1,-1,-4,-5,-3,0,0,-3],-1,0,[3,-1,-1,1,1,-1,-1,3],0,0,[2,2,1,0,0,-1,-2,-2]),
     ([1,-1,-4,-5,-3,-1],1,0,[1,0,1,1,0,1],3,-3260,[1080,359,119,38,12,5]),
     ([1,-1,-4,-5,-3,-1,-1],0,0,[1,0,0,1,0,0,1],4,0,[2,0,1,0,-1,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-2],-1,0,[1,1,1,2,2,1,1,1],1,0,[2,-1,1,1,-1,-1,1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-2,-3],-1,0,[1,-1,1,1,-1,1,1,-1,1],0,0,[2,1,0,2,0,-2,0,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3],-2,0,[1,0,1,1,1,1,0,1],1,0,[3,0,1,2,-2,-1,0,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4],-3,0,[2,1,1,2,1,2,1,1,2],0,0,[2,-1,1,1,0,-1,-1,1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3],-2,0,[1,0,1,1,1,1,1,1,0,1],1,0,[2,0,0,1,0,0,-1,0,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1],1,0,[2,1,2,3,2,3,2,3,2,1,2],3,0,[4,-1,2,1,1,0,-1,-1,-2,1,-4]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1],1,0,[1,0,1,1,1,1,1,1,1,1,0,1],3,0,[3,1,1,2,0,1,-1,0,-2,-1,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3],-1,0,[2,0,1,2,1,2,1,2,1,2,1,0,2],1,0,[3,1,2,2,1,0,0,0,-1,-2,-2,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3,-5],-4,0,[1,0,0,0,0,0,0,0,0,0,0,0,0,1],-1,0,[2,0,1,2,0,1,0,0,-1,0,-2,-1,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3,-5,-4],-3,0,[2,1,0,1,0,0,0,0,0,0,0,1,0,1,2],0,0,[2,-1,1,1,0,0,0,0,0,0,0,-1,-1,1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3,-5,-4,-1],1,0,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],2,0,[5,-1,0,2,0,1,-1,1,-1,1,-1,0,-2,0,1,-5]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3,-5,-4,-2],1,0,[1,-1,1,0,0,0,0,0,0,0,0,0,0,1,-1,1],2,0,[3,1,0,2,1,1,0,0,0,0,-1,-1,-2,0,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3,-5,-5],-3,0,[2,-1,1,1,-1,0,-1,0,-1,0,-1,1,1,-1,2],-1,0,[2,2,2,3,2,1,1,0,-1,-1,-2,-3,-2,-2,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3,-5,-5,-3],-1,0,[1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,1],1,0,[3,-1,3,1,0,2,-1,1,-1,1,-2,0,-1,-3,1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-1,-1,-3,-5,-5,-3,-1],2,0,[1,0,1,0,0,0,-1,0,-1,0,-1,0,0,0,1,0,1],3,0,[3,-1,0,3,-1,1,1,0,0,0,-1,-1,1,-3,0,1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-2],1,0,[2,-1,1,1,-1,1,-1,1,1,-1,2],3,0,[2,1,0,1,1,0,-1,-1,0,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-2,-3],0,0,[1,0,0,1,0,0,0,0,1,0,0,1],2,0,[4,1,3,2,1,2,-2,-1,-2,-3,-1,-4]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-3,-2,-3,-5],-2,0,[1,0,0,0,0,0,-1,0,0,0,0,0,1],-1,0,[2,1,1,2,0,0,-1,-2,-1,-3,-2,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-4],-1,0,[1,-1,1,0,0,0,0,1,-1,1],1,0,[3,1,0,2,0,0,-2,0,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-4,-4,-4],0,0,[1,0,0,1,0,0,0,1,0,0,1],1,0,[4,3,2,2,2,-2,-5,-4,-4,-5,-4]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5],-3,0,[2,-1,1,1,-1,1,1,-1,2],0,0,[2,1,1,1,0,-1,-1,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5],-3,0,[1,0,0,1,0,0,1,0,0,1],0,0,[3,-1,2,2,-1,1,-2,-2,1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3],-1,0,[2,0,1,1,0,0,0,1,1,0,2],2,0,[2,-1,0,2,-1,0,1,-2,0,1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1],1,0,[3,1,2,2,-1,0,0,-1,2,2,1,3],4,0,[2,0,0,1,0,0,0,0,-1,0,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-1],1,0,[3,1,2,3,1,0,1,0,1,3,2,1,3],3,0,[3,-1,1,1,-2,1,0,-1,2,-1,-1,1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-1,-3],-1,0,[1,0,1,1,0,1,0,0,1,0,1,1,0,1],1,0,[3,1,0,1,-1,-1,1,-1,1,1,-1,0,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-1,-3,-5],-3,0,[3,-1,0,2,-2,1,2,-2,2,1,-2,2,0,-1,3],-1,0,[2,1,1,1,-1,-1,0,0,0,1,1,-1,-1,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-1,-3,-5,-5],-3,0,[2,0,0,1,-1,0,1,0,0,1,0,-1,1,0,0,2],-1,0,[3,1,2,2,-1,0,-1,-1,1,1,0,1,-2,-2,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-1,-3,-5,-5,-3],0,0,[1,0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,1],1,0,[4,2,3,5,-1,-1,0,-3,0,3,0,1,1,-5,-3,-2,-4]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-2],1,0,[2,-1,1,1,-1,0,0,0,-1,1,1,-1,2],3,0,[2,1,0,1,0,0,0,0,0,-1,0,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-2,-5],-2,0,[1,0,0,1,0,0,0,0,0,0,1,0,0,1],0,0,[3,0,2,1,-1,0,0,0,0,1,-1,-2,0,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-2,-5,-7],-4,0,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,1],-2,0,[2,0,1,2,-1,0,0,0,0,0,1,-2,-1,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-2,-5,-7,-6],-2,0,[3,-1,1,1,-2,1,0,0,0,0,1,-2,1,1,-1,3],0,0,[3,1,1,2,1,-1,0,0,0,0,1,-1,-2,-1,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-2,-5,-7,-6,-4],1,0,[2,0,0,1,-1,-1,1,0,0,0,1,-1,-1,1,0,0,2],3,0,[2,0,1,1,0,1,0,0,0,0,0,-1,0,-1,-1,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-1,-2,-5,-7,-6,-4,-4],2,0,[1,-1,1,0,-1,1,-1,0,0,0,0,-1,1,-1,0,1,-1,1],3,0,[3,1,1,3,0,1,2,-1,0,0,1,-2,-1,0,-3,-1,-1,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-2],2,0,[3,-2,1,2,-3,1,1,-3,2,1,-2,3],4,0,[2,0,0,1,0,0,0,0,-1,0,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-3,-2,-4],1,0,[2,-1,-1,2,-1,-1,1,-1,-1,2,-1,-1,2],2,0,[3,2,2,2,1,1,0,-1,-1,-2,-2,-2,-3]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-4],0,0,[1,-1,1,0,-1,1,-1,0,1,-1,1],2,0,[2,0,1,2,0,0,0,-2,-1,0,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-5,-4,-4],1,0,[1,0,0,1,-1,0,0,-1,1,0,0,1],2,0,[6,7,6,10,9,4,3,-2,-5,-3,-4,-5]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-6],-3,0,[2,-1,0,1,-1,-1,1,0,-1,2],-1,0,[4,3,3,4,1,-1,-4,-3,-3,-4]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-6,-5],-1,0,[3,1,-1,1,-1,-3,-1,1,-1,1,3],1,0,[1,0,1,1,0,0,0,-1,-1,0,-1]),
     ([1,-1,-4,-5,-3,-1,-1,-3,-5,-6,-5,-4],1,0,[1,-1,1,0,-1,0,0,-1,0,1,-1,1],2,0,[2,1,1,3,1,0,0,-1,-3,-1,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-4],-1,0,[1,-1,1,0,0,1,-1,1],1,0,[2,1,1,1,-1,-1,-1,-2]),
     ([1,-1,-4,-5,-3,-1,-1,-4,-7],-3,0,[3,-1,-1,1,-3,1,-1,-1,3],-2,0,[3,2,3,1,0,-1,-3,-2,-3])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_3583 {t a : ℝ} (a0 : a = (3583:ℝ)+3644*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ 1 := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    3583 3644 1 (by push_cast; exact a0) bW pa pt
    [([1,-1,-4],2,59,[-17,-5,-1],5,0,[1,0,-1]),
     ([1,-1,-4,-10],1,142,[-40,-11,-3,-1],4,0,[2,1,-1,-2]),
     ([1,-1,-4,-10,-18],3,4616,[-1290,-362,-101,-28,-6],4,0,[3,2,0,-2,-3]),
     ([1,-1,-4,-10,-19],1,0,[2,0,-2,-1,1],2,0,[2,3,0,-3,-2]),
     ([1,-1,-4,-11],1,0,[1,-1,-1,1],2,0,[1,1,-1,-1])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_3302 {t a : ℝ} (a0 : a = (3302:ℝ)+3438*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ 2 := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    3302 3438 2 (by push_cast; exact a0) bW pa pt
    [([1,-1,-5],-2,0,[1,-1,1],0,35,[-10,-3,-1]),
     ([1,-1,-5,-8],-4,0,[1,0,0,1],-1,100,[-28,-10,-1,-2]),
     ([1,-1,-5,-8,-8],-4,0,[1,0,0,0,1],0,0,[1,-1,0,1,-1]),
     ([1,-1,-5,-8,-8,-5],-2,0,[1,0,1,1,0,1],1,0,[2,-1,0,0,1,-2]),
     ([1,-1,-5,-8,-8,-5,-1],2,0,[1,1,1,1,1,1,1],3,0,[2,-1,0,0,0,1,-2]),
     ([1,-1,-5,-8,-8,-5,-2],2,0,[1,-1,1,0,1,-1,1],4,0,[2,0,-1,0,1,0,-2]),
     ([1,-1,-5,-8,-8,-5,-2,-2],2,0,[2,-1,0,1,1,0,-1,2],4,0,[2,1,0,-1,1,0,-1,-2]),
     ([1,-1,-5,-8,-8,-5,-2,-2,-5],1,0,[1,0,-1,0,1,0,-1,0,1],2,0,[2,-1,1,1,0,-1,-1,1,-2]),
     ([1,-1,-5,-8,-8,-6],-1,0,[1,-1,1,1,-1,1],2,0,[2,-1,-1,1,1,-2]),
     ([1,-1,-5,-8,-8,-6,-4],0,0,[1,0,0,1,0,0,1],3,0,[3,-3,2,0,-2,3,-3]),
     ([1,-1,-5,-8,-8,-6,-4,-3],0,0,[1,0,0,1,1,0,0,1],2,0,[2,-2,1,2,-2,-1,2,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-3,-3],0,0,[1,-1,1,1,-1,1,1,-1,1],2,0,[2,-1,0,2,0,-2,0,1,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-3,-3,-4],1,0,[1,-1,0,2,-1,-1,2,0,-1,1],2,0,[2,0,0,1,1,-1,-1,0,0,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4],1,0,[1,-1,1,0,0,1,-1,1],4,0,[2,-1,0,1,-1,0,1,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6],-1,0,[2,-1,0,1,-1,1,0,-1,2],2,0,[4,-2,2,1,0,-1,-2,2,-4]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-8],-3,0,[1,0,0,1,0,0,1,0,0,1],-1,0,[2,-2,1,1,-2,2,-1,-1,2,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-8,-8],-2,0,[1,-2,2,0,-2,3,-2,0,2,-2,1],-1,0,[2,-1,0,2,-1,0,1,-2,0,1,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9],-2,0,[1,-1,1,0,0,0,0,1,-1,1],1,0,[2,0,0,1,0,0,-1,0,0,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11],-3,0,[2,-1,0,1,-1,1,-1,1,0,-1,2],0,0,[1,-1,1,0,0,0,0,0,-1,1,-1]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11],-3,0,[2,-1,1,0,0,0,0,0,0,1,-1,2],0,0,[3,-2,1,2,-1,1,-1,1,-2,-1,2,-3]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-9],-1,0,[2,-1,1,1,-1,1,-1,1,-1,1,1,-1,2],1,0,[2,-2,1,0,0,0,0,0,0,0,-1,2,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-9,-7],1,0,[1,-1,1,0,0,0,0,0,0,0,0,1,-1,1],3,0,[3,-1,0,1,-1,1,-1,1,-1,1,-1,0,1,-3]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-9,-7,-7],2,0,[2,-2,1,1,-1,1,-1,1,-1,1,-1,1,1,-2,2],4,0,[3,-1,1,0,0,0,0,0,0,0,0,0,-1,1,-3]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-9,-7,-7,-10],0,0,[3,-2,1,1,0,0,0,0,0,0,0,0,1,1,-2,3],2,0,[7,-4,3,1,-4,1,-4,2,-4,2,-3,2,-3,-4,3,-8]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-9,-7,-7,-10,-14],-3,0,[2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,2],0,0,[2,-1,1,1,0,0,0,0,0,0,0,0,0,-1,-1,1,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-9,-7,-7,-10,-14,-16],-4,0,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],-3,0,[4,-4,1,2,-1,1,-1,1,-1,1,-1,1,-1,1,-2,-1,4,-4]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-9,-7,-7,-10,-14,-17],-2,0,[1,-2,2,-1,0,0,0,0,0,0,0,0,0,0,-1,2,-2,1],-1,0,[1,0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-11,-10],1,0,[2,-3,2,1,-2,2,-2,2,-2,1,2,-3,2],2,0,[5,-1,-1,4,0,0,0,0,0,-4,1,1,-5]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-11,-12],0,0,[1,-2,2,-1,0,0,0,0,-1,2,-2,1],1,0,[1,0,0,1,0,0,0,0,-1,0,0,-1]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-12],-1,0,[2,-2,1,1,-2,2,-2,1,1,-2,2],1,0,[1,0,0,1,0,0,0,-1,0,0,-1]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-6,-9,-12,-15],-1,0,[3,-2,0,2,-1,0,0,-1,2,0,-2,3],0,0,[2,1,1,1,1,1,-1,-1,-1,-1,-1,-2]),
     ([1,-1,-5,-8,-8,-6,-4,-4,-7],2,0,[2,-3,1,2,-4,2,1,-3,2],3,0,[2,0,0,1,0,-1,0,0,-2]),
     ([1,-1,-5,-8,-8,-6,-5],2,0,[1,-1,0,1,0,-1,1],4,0,[4,0,-1,0,1,0,-4]),
     ([1,-1,-5,-8,-8,-6,-5,-7],1,0,[2,-1,-1,1,1,-1,-1,2],4,0,[3,0,1,1,-1,-1,0,-3]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-11],-2,0,[2,0,-1,0,1,0,-1,0,2],1,0,[1,-1,0,1,0,-1,0,1,-1]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-11,-14],-4,0,[1,0,0,0,0,0,0,0,0,1],-2,0,[3,-2,-1,2,2,-2,-2,1,2,-3]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-11,-14,-14],-3,0,[1,-1,0,1,0,-1,0,1,0,-1,1],-2,0,[4,-1,-4,0,4,0,-4,0,4,1,-4]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-11,-15],-2,0,[1,-2,1,1,-1,-1,1,1,-2,1],-1,0,[2,0,-1,2,1,-1,-2,1,0,-2]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-12],-1,0,[2,-1,0,0,0,0,0,-1,2],2,0,[2,0,0,1,0,-1,0,0,-2]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-12,-17],-3,0,[4,-1,-2,2,-2,-2,2,-2,-1,4],-1,0,[2,-1,1,1,0,0,-1,-1,1,-2]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-12,-17,-20],-2,0,[1,-2,2,-1,0,0,0,-1,2,-2,1],-1,0,[1,0,0,1,0,0,0,-1,0,0,-1]),
     ([1,-1,-5,-8,-8,-6,-5,-7,-12,-18],-2,0,[5,-4,-1,4,-3,-3,4,-1,-4,5],-1,0,[2,1,1,1,1,-1,-1,-1,-1,-2]),
     ([1,-1,-5,-8,-8,-7],2,0,[1,-2,1,1,-2,1],3,0,[1,0,-1,1,0,-1]),
     ([1,-1,-5,-8,-9],-3,0,[1,-1,1,-1,1],0,-339,[98,29,8,2,1]),
     ([1,-1,-5,-8,-9,-8],-3,0,[2,0,1,1,0,2],0,0,[2,-3,3,-3,3,-2]),
     ([1,-1,-5,-8,-9,-8,-5],-1,0,[1,0,1,0,1,0,1],1,0,[2,-2,1,0,-1,2,-2]),
     ([1,-1,-5,-8,-9,-8,-5,-2],2,0,[1,-1,1,0,0,1,-1,1],4,0,[2,-1,0,0,0,0,1,-2]),
     ([1,-1,-5,-8,-9,-8,-5,-2,-2],3,0,[1,-1,0,1,-1,1,0,-1,1],4,0,[3,0,1,-1,0,1,-1,0,-3]),
     ([1,-1,-5,-8,-9,-8,-6],1,0,[1,-2,3,-3,3,-2,1],3,0,[2,-1,1,0,-1,1,-2]),
     ([1,-1,-5,-8,-9,-8,-6,-6],3,0,[1,-1,1,0,0,1,-1,1],5,0,[1,0,0,0,0,0,0,-1]),
     ([1,-1,-5,-8,-9,-8,-6,-6,-10],2,0,[1,-1,0,0,0,0,0,-1,1],3,0,[3,1,1,0,0,0,-1,-1,-3]),
     ([1,-1,-5,-8,-9,-9],-2,0,[1,-1,1,1,-1,1],0,1934,[-562,-164,-47,-14,-4,-1]),
     ([1,-1,-5,-8,-9,-9,-8],-2,0,[1,0,0,1,0,0,1],-1,3260,[-934,-299,-61,-23,-25,22,-14])] (by decide +kernel)

include pos sym ip sl su irr pu us hW w0 wi h0 h1 b0 bf in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 15000 in
lemma checked_3808 {t a : ℝ} (a0 : a = (3808:ℝ)+3864*t) (bW : 1000+1000*t=a*u)
    (pa : 0 < a) (pt : 0 ≤ t) : b 1 ≠ 2 := by
  exact tilted_tree pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi
    3808 3864 2 (by push_cast; exact a0) bW pa pt
    [([1,-1,-5],2,59,[-16,-4,-1],5,0,[1,0,-1]),
     ([1,-1,-5,-12],2,285,[-76,-20,-5,-1],4,0,[2,1,-1,-2]),
     ([1,-1,-5,-12,-22],2,481,[-127,-33,-8,-2,-1],5,0,[1,0,0,0,-1]),
     ([1,-1,-5,-12,-22,-35],4,9258,[-2433,-639,-168,-44,-11,-2],5,0,[1,0,0,0,0,-1]),
     ([1,-1,-5,-12,-22,-36],2,0,[1,0,-1,-1,0,1],4,0,[1,1,0,0,-1,-1]),
     ([1,-1,-5,-12,-22,-36,-53],4,0,[2,1,-2,-2,-2,1,2],5,0,[1,1,1,0,-1,-1,-1]),
     ([1,-1,-5,-13],2,0,[1,-1,-1,1],3,0,[1,1,-1,-1])] (by decide +kernel)
end

lemma band_param {x L U : ℝ} (l : 0 < L) (a : L ≤ 1000*x) (b : 1000*x < U) :
    ∃ t z : ℝ, z = L+U*t ∧ 1000+1000*t=z*x⁻¹ ∧ 0 < z ∧ 0 ≤ t := by
  let t := (1000*x-L)/(U-1000*x)
  have p : 0 ≤ t := div_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b.le)
  have h : 0 < x := by linarith
  have hu : 0 < U := by linarith
  refine ⟨t,L+U*t,rfl,?_,by positivity,p⟩
  have e : t*(U-1000*x) = 1000*x-L := div_mul_cancel₀ _ (sub_pos.mpr b).ne'
  rw [←div_eq_mul_inv, eq_div_iff h.ne']
  linarith

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

   {x s : ℝ} {f b : ℕ → ℤ} {v : ℕ → V} {W : V}
   (h0 : f 0 = 1) (h1 : f 1 = -1) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1) - f i - f (i+2))
   (ip : ∀ i j, K (v i) (v j) = (b (i-j+(j-i)):ℝ) + (s-2)*f (i-j+(j-i)))
   (sl : 2 < s) (su : s < 2+1321/50000)
   (irr : ∀ a b : ℤ, (a:ℝ)+s*b=0 → b = 0)
    {u : ℝ} (pu : 0 < u) (us : u < 1)
    (hW : (1-u^2)*(u^2*K W W) = 2*u-s*u^2)
    (w0 : u*K (v 0) W = 1+u)
    (wi : ∀ i, K (v (i+1)) W = u*K (v i) W + ((b (i+1):ℝ)+(s-2)*f (i+1)))

include pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi in
set_option maxHeartbeats 1300000 in
lemma check_band_2 (hx : 1 < x) (ux : u = x⁻¹)
    (lo : (x-1)*(x^2-s*x+1) ≤ ((b 1:ℝ)+4)*x) (hi : ((b 1:ℝ)+4)*x ≤ 2*(x^2-1))
    (hk : b 1 = -2) : 1839 ≤ 1000*x ∧ 1000*x < 2680 := by
  rw [hk] at lo hi
  push_cast at lo hi
  have l : 1618 ≤ 1000*x := by
    by_contra! h
    have p : 0 < 1618+1000*x-1000 := by linarith
    linarith only [hi, mul_pos (sub_pos.mpr h) p]
  have r : 1000*x < 2787 := by
    by_contra! h
    have k : 0 ≤ x-2787/1000 := by linarith
    have g := mul_pos (mul_pos (sub_pos.mpr hx) (show 0 < x by linarith)) (sub_pos.mpr su)
    linarith only [lo,g,k,sq_nonneg (x-2787/1000),pow_nonneg k 3]
  constructor
  · by_contra! t
    obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) l t
    rw [← ux] at f'
    exact checked_1618 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk
  by_contra! t
  obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) t r
  rw [←ux] at f'
  exact checked_2680 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk

include pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi in
set_option maxHeartbeats 1300000 in
lemma check_band_3 (hx : 1 < x) (ux : u = x⁻¹)
    (lo : (x-1)*(x^2-s*x+1) ≤ ((b 1:ℝ)+4)*x) (hi : ((b 1:ℝ)+4)*x ≤ 2*(x^2-1))
    (hk : b 1 = -1) : 2204 ≤ 1000*x ∧ 1000*x < 3033 := by
  rw [hk] at lo hi
  push_cast at lo hi
  have l : 2000 ≤ 1000*x := by
    by_contra! h
    have p : 0 < 2000+1000*x-1500 := by linarith
    linarith only [hi, mul_pos (sub_pos.mpr h) p]
  have r : 1000*x < 3121 := by
    by_contra! h
    have k : 0 ≤ x-3121/1000 := by linarith
    have g := mul_pos (mul_pos (sub_pos.mpr hx) (show 0 < x by linarith)) (sub_pos.mpr su)
    linarith only [lo,g,k,sq_nonneg (x-3121/1000),pow_nonneg k 3]
  constructor
  · by_contra! t
    obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) l t
    rw [← ux] at f'
    exact checked_2000 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk
  by_contra! t
  obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) t r
  rw [←ux] at f'
  exact checked_3033 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk

include pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi in
set_option maxHeartbeats 1300000 in
lemma check_band_4 (hx : 1 < x) (ux : u = x⁻¹)
    (lo : (x-1)*(x^2-s*x+1) ≤ ((b 1:ℝ)+4)*x) (hi : ((b 1:ℝ)+4)*x ≤ 2*(x^2-1))
    (hk : b 1 = 0) : 2584 ≤ 1000*x ∧ 1000*x < 3325 := by
  rw [hk] at lo hi
  push_cast at lo hi
  have l : 2414 ≤ 1000*x := by
    by_contra! h
    have p : 0 < 2414+1000*x-2000 := by linarith
    linarith only [hi, mul_pos (sub_pos.mpr h) p]
  have r : 1000*x < 3400 := by
    by_contra! h
    have k : 0 ≤ x-3400/1000 := by linarith
    have g := mul_pos (mul_pos (sub_pos.mpr hx) (show 0 < x by linarith)) (sub_pos.mpr su)
    linarith only [lo,g,k,sq_nonneg (x-3400/1000),pow_nonneg k 3]
  constructor
  · by_contra! t
    obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) l t
    rw [← ux] at f'
    exact checked_2414 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk
  by_contra! t
  obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) t r
  rw [←ux] at f'
  exact checked_3325 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk

include pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi in
set_option maxHeartbeats 1300000 in
lemma check_band_5 (hx : 1 < x) (ux : u = x⁻¹)
    (lo : (x-1)*(x^2-s*x+1) ≤ ((b 1:ℝ)+4)*x) (hi : ((b 1:ℝ)+4)*x ≤ 2*(x^2-1))
    (hk : b 1 = 1) : 3014 ≤ 1000*x ∧ 1000*x < 3583 := by
  rw [hk] at lo hi
  push_cast at lo hi
  have l : 2850 ≤ 1000*x := by
    by_contra! h
    have p : 0 < 2850+1000*x-2500 := by linarith
    linarith only [hi, mul_pos (sub_pos.mpr h) p]
  have r : 1000*x < 3644 := by
    by_contra! h
    have k : 0 ≤ x-3644/1000 := by linarith
    have g := mul_pos (mul_pos (sub_pos.mpr hx) (show 0 < x by linarith)) (sub_pos.mpr su)
    linarith only [lo,g,k,sq_nonneg (x-3644/1000),pow_nonneg k 3]
  constructor
  · by_contra! t
    obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) l t
    rw [← ux] at f'
    exact checked_2850 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk
  by_contra! t
  obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) t r
  rw [←ux] at f'
  exact checked_3583 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk

include pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi in
set_option maxHeartbeats 1300000 in
lemma check_band_6 (hx : 1 < x) (ux : u = x⁻¹)
    (lo : (x-1)*(x^2-s*x+1) ≤ ((b 1:ℝ)+4)*x) (hi : ((b 1:ℝ)+4)*x ≤ 2*(x^2-1))
    (hk : b 1 = 2) : 3438 ≤ 1000*x ∧ 1000*x < 3808 := by
  rw [hk] at lo hi
  push_cast at lo hi
  have l : 3302 ≤ 1000*x := by
    by_contra! h
    have p : 0 < 3302+1000*x-3000 := by linarith
    linarith only [hi, mul_pos (sub_pos.mpr h) p]
  have r : 1000*x < 3864 := by
    by_contra! h
    have k : 0 ≤ x-3864/1000 := by linarith
    have g := mul_pos (mul_pos (sub_pos.mpr hx) (show 0 < x by linarith)) (sub_pos.mpr su)
    linarith only [lo,g,k,sq_nonneg (x-3864/1000),pow_nonneg k 3]
  constructor
  · by_contra! t
    obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) l t
    rw [← ux] at f'
    exact checked_3302 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk
  by_contra! t
  obtain ⟨t,z,e,f',pz,pt⟩ := band_param (by norm_num) t r
  rw [←ux] at f'
  exact checked_3808 pos sym h0 h1 b0 bf ip sl su irr pu us hW w0 wi e f' pz pt hk
end

-- Any counterexample must belong to one of five explicit bands

set_option maxHeartbeats 2500000 in
theorem counterexample_bands {θ σ ρ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0)
    (hzρ : aeval ρ lehmer = 0) (hr : σ < ρ) :
    let m := (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff
    (m = 2 ∧ 1839 ≤ 1000*θ ∧ 1000*θ < 2680) ∨
    (m = 3 ∧ 2204 ≤ 1000*θ ∧ 1000*θ < 3033) ∨
    (m = 4 ∧ 2584 ≤ 1000*θ ∧ 1000*θ < 3325) ∨
    (m = 5 ∧ 3014 ≤ 1000*θ ∧ 1000*θ < 3583) ∨
    (m = 6 ∧ 3438 ≤ 1000*θ ∧ 1000*θ < 3808) := by
  dsimp only
  obtain ⟨sl,su⟩ := trace_bounds hs hr hzρ
  have hu : σ+σ⁻¹ < 3 := by linarith
  have irr := no_rat_trace (two_roots (minpoly.monic h.1) hs e hz).2 sl hu
  obtain ⟨f,b,K,v,W,h0,h1,b0,bf,np,pos,sym,ip,ww,w0,w1,⟨w,iw⟩,wi,cm,_⟩ := moment_bridge h e hs sl hu hz
  have ne := separated h e hs sl hu hz
  obtain ⟨d,_,lo,hi⟩ := short_limits pos sym h0 h1 b0 bf ip h.2.1 sl ne ww w0 w1
  have ub := upper_b pos sym h0 h1 b0 bf ip sl su
  obtain ⟨a,_,_,_⟩ := coefficient_range h.2.1 su d lo hi ub
  have exc := edge_impossible pos sym h0 h1 b0 bf ip sl su irr np
    (inv_pos.mpr (by linarith : 0 < σ)) (inv_lt_one_of_one_lt₀ hs) (strict_lehmer hs hr hzρ) iw
  have hθ := h.2.1
  have pt : 0 < θ := by linarith
  have pu := inv_pos.mpr pt
  have us := inv_lt_one_of_one_lt₀ hθ
  have sq : 0 < 1-(θ⁻¹)^2 := by nlinarith
  have hW : (1-(θ⁻¹)^2)*((θ⁻¹)^2*K W W) = 2*θ⁻¹-(σ+σ⁻¹)*(θ⁻¹)^2 := by
    rw [ww,mul_left_comm, mul_div_cancel₀ _ sq.ne']
    field_simp
  have v0 : θ⁻¹*K (v 0) W = 1+θ⁻¹ := by rw [w0,mul_add,inv_mul_cancel₀ pt.ne',mul_one]
  have cb := bf 0
  norm_num at cb
  have t : b 1 = -2 ∨ b 1 = -1 ∨ b 1 = 0 ∨ b 1 = 1 ∨ b 1 = 2 := by
    by_contra! bad
    apply exc
    omega
  rcases t with t|t|t|t|t
  · left; refine ⟨by omega,?_⟩
    exact check_band_2 pos sym h0 h1 b0 bf ip sl su irr pu us hW v0 wi hθ rfl lo hi t
  · right; left; refine ⟨by omega,?_⟩
    exact check_band_3 pos sym h0 h1 b0 bf ip sl su irr pu us hW v0 wi hθ rfl lo hi t
  · right; right; left; refine ⟨by omega,?_⟩
    exact check_band_4 pos sym h0 h1 b0 bf ip sl su irr pu us hW v0 wi hθ rfl lo hi t
  · right; right; right; left; refine ⟨by omega,?_⟩
    exact check_band_5 pos sym h0 h1 b0 bf ip sl su irr pu us hW v0 wi hθ rfl lo hi t
  · right; right; right; right; refine ⟨by omega,?_⟩
    exact check_band_6 pos sym h0 h1 b0 bf ip sl su irr pu us hW v0 wi hθ rfl lo hi t

-- Separate the reciprocal pair from a positive kernel

section
variable {S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))} {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)}
  {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {A B : ℂ[X]} {f : ℕ → ℤ}
  (hs : ∀ M p, S M p = M (X*p))
  (gt : ∀ M N, G M N - G (S M) (S N) = M B * conj (N B) - M A * conj (N A))
  (gz : S (L 0) = 0) (gh : ∀ i, S (L (i+1)) = L i)
  (lf : ∀ i, L i B = f i)
  (la : ∀ i, L i A = (if i = 0 then 1 else 0) - (f i : ℂ))
  (gf : f 0 = 1)


include hs gt gz gh lf la gf in
lemma at_pole {x : ℝ} (hx : 1-x^2 ≠ 0)
    (hq : eval (x:ℂ) (B+A) = 0) (hb : eval (x:ℂ) B ≠ 0) :
    ∃ E : (ℂ[X] →ₗ[ℂ] ℂ), G E E = 0 ∧ (∀ i, G (L i) E = (x:ℂ)^i) ∧
      (∀ M, G M E = 0 → G M (leval (x:ℂ)) = 0) := by
  let z := eval (x:ℂ) B
  let E := leval (x:ℂ)
  have hE : G E E = 0 := by
    have h := gram_eval hs gt x
    rw [eval_add] at hq
    rw [eq_neg_of_add_eq_zero_left hq, map_neg, neg_mul_neg, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hx)
  have hp (i : ℕ) : G (L i) E = (x:ℂ)^i * conj z := by
    induction i with
    | zero => rw [pow_zero,one_mul];exact gram_row_zero gt gz lf la gf _
    | succ i ih =>
      have t := gram_row hs gt gh lf la x i
      rw [hq,map_zero,mul_zero,sub_eq_zero] at t
      rw [show G (L (i+1)) E = _ from t,ih,pow_succ]
      ring
  have nz : conj z ≠ 0 := (_root_.map_ne_zero _).mpr hb
  refine ⟨z⁻¹ • E, ?_, ?_, ?_⟩
  · rw [G.map_smul,LinearMap.smul_apply,map_smulₛₗ,hE,smul_zero,smul_zero]
  · intro i
    rw [map_smulₛₗ,hp,smul_eq_mul,map_inv₀,mul_left_comm,inv_mul_cancel₀ nz,mul_one]
  · intro M hM
    rw [map_smulₛₗ,smul_eq_mul,map_inv₀] at hM
    exact (mul_eq_zero.mp hM).resolve_left (inv_ne_zero nz)
end

set_option maxHeartbeats 1900000 in
lemma split_nulls {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)} {L : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)} {M E : (ℂ[X] →ₗ[ℂ] ℂ)} {σ : ℝ} {f : ℕ → ℤ}
    (hs : 1 < σ) (ge : ∀ x y, G x y = conj (G y x))
    (gr : ∀ i j, G (L i) (L j) = (f (i-j+(j-i)):ℂ))
    (hm : G M M = 0)
    (p : ∀ i, G (L i) M = (σ:ℂ)^i)
    (q : ∀ i, G (L i) E = (↑(σ⁻¹:ℝ):ℂ)^i)
    (hp : ∀ N, G N E = 0 → 0 ≤ (G N N).re) :
    ∃ (K : (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] ℝ) (u : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)) (c : ℝ),
      (∀ x, 0 ≤ K x x) ∧ (∀ x y, K x y = K y x) ∧
      (∀ i j, K (u i) (u j) =
          let n := i-j+(j-i)
          (f n:ℝ) - c*(σ^n+(σ⁻¹)^n)) := by
  have hs0 : 0 < σ := by linarith
  have a : G (L 0) E ≠ 0 := by rw [q,pow_zero];exact one_ne_zero
  obtain ⟨K,pos,sym,hK⟩ := pos_real ge _ _ a hp zero_lt_one
  have he (x y : (ℂ[X] →ₗ[ℂ] ℂ)) (u : G x E = 0) (v : G y E = 0) : K x y = (G x y).re :=
    (one_mul _).symm.trans (hK x y u v)
  let z := (G M E)⁻¹
  have nz : G M E ≠ 0 := by
    intro bad
    let J := L 1 - (↑(σ⁻¹:ℝ):ℂ) • L 0
    have j : G J E = 0 := by
      dsimp only [J]
      rw [map_sub,LinearMap.sub_apply,G.map_smul,LinearMap.smul_apply,q 1,q 0,pow_one,pow_zero,
        smul_eq_mul,mul_one,sub_self]
    have cm : K M M = 0 := by rw [he M M bad bad,hm,Complex.zero_re]
    have w := gram_zero pos sym M J cm
    rw [sym,he _ _ j bad] at w
    dsimp only [J] at w
    rw [map_sub,LinearMap.sub_apply,G.map_smul,LinearMap.smul_apply,p 1,p 0,pow_one,pow_zero,
      smul_eq_mul,mul_one,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at w
    linarith [inv_lt_one_of_one_lt₀ hs]
  let u (i : ℕ) := L i - ((↑(σ⁻¹:ℝ):ℂ)^i*z) • M
  have uv (i : ℕ) : G (u i) E = 0 := by
    dsimp only [u,z]
    rw [map_sub,LinearMap.sub_apply,G.map_smul,LinearMap.smul_apply,q,smul_eq_mul,mul_assoc,
      inv_mul_cancel₀ nz,mul_one,sub_self]
  have pm (i : ℕ) : G M (L i) = (σ:ℂ)^i := by rw [ge,p,map_pow,Complex.conj_ofReal]
  have mul (i j : ℕ) : (σ⁻¹)^i*σ^j + (σ⁻¹)^j*σ^i =
      σ^(i-j+(j-i))+(σ⁻¹)^(i-j+(j-i)) := by
    rcases le_total i j with h|h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show i-(i+d)+(i+d-i)=d by omega,pow_add,pow_add,inv_pow]
      field_simp
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j+d-j+(j-(j+d))=d by omega,pow_add,pow_add,inv_pow]
    field_simp
    ring
  refine ⟨K,u,z.re,pos,sym,?_⟩
  intro i j
  dsimp only
  rw [he _ _ (uv i) (uv j),←mul]
  dsimp only [u]
  simp only [map_sub, LinearMap.sub_apply, G.map_smul, LinearMap.smul_apply, map_smulₛₗ,
    smul_eq_mul, gr,hm,pm,p,mul_zero,sub_zero,map_mul,Complex.conj_ofReal,
    Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.intCast_re,
    ←Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)
   {σ c : ℝ} {f b : ℕ → ℤ} {u : ℕ → V} (hs : 1 < σ)
   (h0 : f 0 = 1) (h1 : f 1 = -1) (h2 : 1-f 2 ≠ 0) (b0 : b 0 = 4)
   (bf : ∀ i, b (i+1) = 2*f (i+1)-f i-f (i+2))
   (hh : (∀ i j, K (u i) (u j) =
          let n := i-j+(j-i)
          (f n:ℝ) - c*(σ^n+(σ⁻¹)^n)))

include pos sym hs h0 h1 h2 b0 bf hh in
set_option maxHeartbeats 1600000 in
lemma strip_pole :
    ∃ (w : ℕ → V) (A : ℝ), 0 < A ∧ A ≤ 2 ∧
      (∀ i j, K (w i) (w j) =
          let n := i-j+(j-i)
          (b n:ℝ)-A*(σ^n+(σ⁻¹)^n)) := by
  have ps : 0 < σ := by linarith
  have pe : 2 < σ+σ⁻¹ := by
    apply lt_of_mul_lt_mul_left _ ps.le
    rw [mul_add, mul_inv_cancel₀ ps.ne']
    linarith [sq_pos_of_pos (sub_pos.mpr hs)]
  have cn : c < 0 := by
    by_contra! h
    have xx : K (u 0+u 1) (u 0+u 1) = -2*c*(2+σ+σ⁻¹) := by
      simp only [map_add,LinearMap.add_apply,hh]
      norm_num [h0,h1]
      ring
    have z : c = 0 := by
      by_contra hc
      have p := pos (u 0+u 1)
      rw [xx] at p
      linarith [mul_pos (h.lt_of_ne (Ne.symm hc)) (show 0 < 2+σ+σ⁻¹ by linarith)]
    have he := gram_zero pos sym _ (u 2) (xx.trans (by rw [z];ring))
    rw [map_add,LinearMap.add_apply,hh,hh] at he
    norm_num [z,h1] at he
    exact h2 (by exact_mod_cast (show 1-(f 2:ℝ)=0 by linarith))
  let A := -c*(σ+σ⁻¹-2)
  have pa : 0 < A := mul_pos (neg_pos.mpr cn) (sub_pos.mpr pe)
  let w (i : ℕ) := u (i+1) - u i
  have ww (i j : ℕ) : K (w i) (w j) =
        let n := i-j+(j-i)
        (b n:ℝ)-A*(σ^n+(σ⁻¹)^n) := by
    let d (i : ℕ) := (f i:ℝ)-c*(σ^i+(σ⁻¹)^i)
    have id (i j : ℕ) : K (u i) (u j) = d (i-j+(j-i)) := hh i j
    have e0 : d 0 - d 1 - (d 1 - d 0) = 4-A*2 := by
      dsimp only [d,A];rw [h0,h1];push_cast;ring
    have e (i : ℕ) : d (i+1)-d i-(d (i+2)-d (i+1)) =
        (b (i+1):ℝ)-A*(σ^(i+1)+(σ⁻¹)^(i+1)) := by
      dsimp only [d,A]
      rw [bf,pow_succ σ (i+1),pow_succ σ i,pow_succ σ⁻¹ (i+1),pow_succ σ⁻¹ i]
      push_cast
      field_simp
      ring
    simp only [w,map_sub,LinearMap.sub_apply,id]
    rcases lt_trichotomy i j with lt|eq|gt
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
      rw [show i+1-(i+k+1+1)+(i+k+1+1-(i+1))=k+1 by omega,
          show i+1-(i+k+1)+(i+k+1-(i+1))=k by omega,
          show i-(i+k+1+1)+(i+k+1+1-i)=k+2 by omega,
          show i-(i+k+1)+(i+k+1-i)=k+1 by omega]
      linarith [e k]
    · subst j
      simp only [Nat.sub_self, zero_add,show i+1-i+(i-(i+1))=1 by omega,
        show i-(i+1)+(i+1-i)=1 by omega,b0,pow_zero,Int.cast_ofNat]
      linarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt gt
      rw [show j+k+1+1-(j+1)+(j+1-(j+k+1+1))=k+1 by omega,
          show j+k+1+1-j+(j-(j+k+1+1))=k+2 by omega,
          show j+k+1-(j+1)+(j+1-(j+k+1))=k by omega,
          show j+k+1-j+(j-(j+k+1))=k+1 by omega]
      linarith [e k]
  have h := pos (w 0)
  rw [ww] at h
  norm_num [b0] at h
  exact ⟨w,A,pa,by linarith,ww⟩
end

set_option maxHeartbeats 1600000 in
lemma positive_remainder {θ σ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ) (hl : 2 < σ+σ⁻¹) (hu : σ+σ⁻¹ < 3)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0) 
    (hnz : (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff ≠ 0) :
    ∃ (K : (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] (ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℝ] ℝ) (w : ℕ → (ℂ[X] →ₗ[ℂ] ℂ)) (b : ℕ → ℤ) (A : ℝ),
      (∀ x, 0 ≤ K x x) ∧ (∀ x y, K x y = K y x) ∧ b 0 = 4 ∧ 0 < A ∧ A ≤ 2 ∧
      (∀ i j, K (w i) (w j) =
          let n := i-j+(j-i)
          (b n:ℝ)-A*(σ^n+(σ⁻¹)^n)) := by
  let r := σ⁻¹
  have ps : 0 < σ := by linarith
  have hr : 0 < r := inv_pos.mpr ps
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ hs
  let p := minpoly ℤ θ
  let B := p.reverse.map (algebraMap ℤ ℂ)
  let A := (X*(C (p.coeff 0)*p)).map (algebraMap ℤ ℂ)
  obtain ⟨L,f,b,h0,hx,lf,la,g0,g1,b0,bf,np,qr,br,cm,_⟩ :=
    coeff_data (minpoly.monic h.1) e hr hr' (two_roots (minpoly.monic h.1) hs e hz).1
      (no_inverse_root h e hs hl hu hz)
  let S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)) :=
    { toFun := fun L => L.comp (LinearMap.mulLeft ℂ X)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sh : ∀ M t, S M t = M (X*t) := fun _ _ => rfl
  have gz : S (L 0) = 0 := by
    apply LinearMap.ext
    intro t
    rw [sh, h0, lcoeff_apply, coeff_X_mul_zero]
    rfl
  have gh : ∀ i, S (L (i+1)) = L i := fun i => LinearMap.ext (hx i)
  obtain ⟨G, sy, gg, gp⟩ := kernel_red h S sh
  have gt : ∀ M N, G M N - G (S M) (S N) = M B * conj (N B) - M A * conj (N A) := by
    intro M N
    rw [gg]
    change M B * conj (N B) - _ = _
    congr 1
    dsimp only [A, p]
    rcases e with ep|ep <;> rw [ep] <;> simp
  have gr := gram_eq gt gz gh lf la g0
  obtain ⟨nn, orth, gE⟩ := at_small_zero sh gt gz gh lf la g0 hr hr' qr
  have qs : eval (σ:ℂ) (B+A) = 0 := by
    have e0 : p.reverse + X*(C (p.coeff 0)*p) = C (p.coeff 0)*(X*p+C (p.coeff 0)*p.reverse) := by
      dsimp only [p]
      rcases e with h|h <;> rw [h] <;> simp
      ring
    dsimp only [A,B]
    rw [← Polynomial.map_add,e0,evalCM]
    dsimp only [p]
    rw [map_mul,hz,mul_zero,Complex.ofReal_zero]
  have bs : eval (σ:ℂ) B ≠ 0 := by
    dsimp only [B,p]
    rw [evalCM]
    apply Complex.ofReal_ne_zero.mpr
    intro hbr
    have hh := reverse_point (inv_ne_zero ps.ne') (minpoly ℤ θ)
    rw [inv_inv, hbr, zero_mul] at hh
    have mr : aeval σ⁻¹ (minpoly ℤ θ).reverse ≠ 0 := no_inverse_root h e hs hl hu hz
    have eq := (two_roots (minpoly.monic h.1) hs e hz).1
    rw [map_add,map_mul,map_mul,←hh,mul_zero,zero_add,aeval_C] at eq
    rcases e with h|h <;> rw [h] at eq <;> simp [mr] at eq
  obtain ⟨M,hm,pm,_⟩ := at_pole sh gt gz gh lf la g0 (by nlinarith : 1-σ^2 ≠ 0) qs bs
  obtain ⟨E,_,qE,qm⟩ := at_pole sh gt gz gh lf la g0 (by nlinarith : 1-r^2 ≠ 0) qr br
  obtain ⟨K,v,c,pos,sym,hsplit⟩ := split_nulls hs sy gr hm pm qE (fun N hN => gp _ nn br N (qm N hN))
  obtain ⟨w,c',pw,uw,mid⟩ := strip_pole pos sym hs g0 g1 (by rwa [←cm]) b0 bf hsplit
  exact ⟨K,w,b,c',pos,sym,b0,pw,uw,mid⟩

-- Bounds for finite Fourier matrices tested on Gram matrices

open scoped MatrixOrder

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

include pos sym in
lemma factored_power {ι : Type} [Fintype ι] (w : ι → V) (k : ℕ) :
    ∃ R : ι → ι → ℝ, ∀ i j, (K (w i) (w j))^k = ∑ t, R t i * R t j := by
  classical
  let M (d : ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => (K (w i) (w j))^d
  have hK : (M 1).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [M,Matrix.conjTranspose_apply,sym (w j) (w i)]
    intro x
    have h := pos (∑ i, x i • w i)
    simpa only [M, dotProduct, Matrix.mulVec, Matrix.of_apply, pow_one,
      Pi.star_apply, star_trivial, Finset.mul_sum, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,sym,mul_comm,mul_left_comm,mul_assoc] using h
  have ps (d : ℕ) : (M d).PosSemidef := by
    induction d with
    | zero =>
      have he : M 0 = Matrix.vecMulVec (fun _ => 1) (star (fun _ => (1:ℝ))) := by
        ext; simp [M,Matrix.vecMulVec]
      rw [he]
      exact Matrix.posSemidef_vecMulVec_self_star _
    | succ d ih =>
      have he : M (d+1) = (M d).hadamard (M 1) := by
        ext; simp [M,Matrix.hadamard_apply,pow_succ]
      rw [he]
      exact ih.hadamard hK
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ps k).nonneg
  refine ⟨fun i j => B i j,?_⟩
  intro i j
  change M k i j = _
  rw [hB,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,star_trivial]
end

section
open scoped ComplexConjugate
open Finset
variable {N : ℕ} {ζ : ℂ} (hr : IsPrimitiveRoot ζ N) (hu : ‖ζ‖ = 1)

include hr hu in
lemma fourier_orth (i j : Fin N) :
    (∑ k : Fin N, ζ^(i.val*k.val)*conj (ζ^(j.val*k.val))) =
      if i=j then (N:ℂ) else 0 := by
  have h (k : ℕ) : ζ^(i.val*k)*conj (ζ^(j.val*k)) =
      (ζ^i.val*conj (ζ^j.val))^k := by simp only [mul_pow,map_pow,pow_mul]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range]
  have eq : ζ^j.val*conj (ζ^j.val) = 1 := by
    rw [Complex.mul_conj,←Complex.sq_norm,norm_pow,hu,one_pow,one_pow,Complex.ofReal_one]
  split
  next y =>
    subst i
    rw [eq]; simp
  next y =>
    have ne : ζ^i.val*conj (ζ^j.val) ≠ 1 := by
      intro e
      have z : ζ^i.val = ζ^j.val := by
        linear_combination ζ^j.val * e - ζ^i.val * eq
      exact y (Fin.ext (hr.pow_inj i.isLt j.isLt z))
    rw [geom_sum_eq ne, mul_pow, ←map_pow, ←pow_mul, ←pow_mul, mul_comm i.val N,
      mul_comm j.val N, pow_mul,pow_mul,hr.pow_eq_one]
    simp

include hr hu in
lemma fourier_norm (x : Fin N → ℝ) :
    (∑ k : Fin N, ‖∑ i, ζ^(i.val*k.val)*(x i:ℂ)‖^2) =
      (N:ℝ)*∑ i, (x i)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,map_sum,map_mul,
    Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin N, (x i:ℂ)*x j * (∑ k : Fin N, ζ^(j.val*k.val)*conj (ζ^(i.val*k.val))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (by intros; ring)
    _ = _ := by
      simp_rw [fourier_orth hr hu]
      simp [mul_ite]
      ring
end

lemma fourier_bilinear {N : ℕ} {ζ : ℂ} {L : ℝ}
    (hr : IsPrimitiveRoot ζ N) (hu : ‖ζ‖ = 1)
    (hl : 0 < L) (he : L^2 = N)
    (x y : Fin N → ℝ) :
    2*‖∑ j : Fin N, ∑ i : Fin N, ζ^(i.val*j.val)*((x i:ℂ)*y j)‖ ≤
      L*((∑ i, (x i)^2)+(∑ j, (y j)^2)) := by
  let g (j : Fin N) := ∑ i : Fin N, ζ^(i.val*j.val)*(x i:ℂ)
  have de (j : Fin N) : ∑ i : Fin N, ζ^(i.val*j.val)*((x i:ℂ)*y j) = g j*(y j:ℂ) := by
    dsimp only [g]
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [de]
  have h (j : Fin N) : 2*L*‖g j*(y j:ℂ)‖ ≤ ‖g j‖^2+L^2*(y j)^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←sq_abs (y j)]
    linarith [sq_nonneg (‖g j‖-L*|y j|)]
  have c := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at c
  have norm : (∑ j, ‖g j‖^2)=(N:ℝ)*∑ i, (x i)^2 := fourier_norm hr hu x
  rw [norm,←he] at c
  have d := norm_sum_le (Finset.univ) (fun j => g j*(y j:ℂ))
  apply le_of_mul_le_mul_left _ hl
  linarith only [c,mul_le_mul_of_nonneg_left d hl.le]

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

include pos sym in
set_option maxHeartbeats 1200000 in
lemma power_bound {N : ℕ} {ζ : ℂ} {L : ℝ}
    (hr : IsPrimitiveRoot ζ N) (hu : ‖ζ‖ = 1)
    (hl : 0 < L) (he : L^2 = N) (x y : Fin N → V)
    (px : ∀ i, K (x i) (x i) ≤ 4) (py : ∀ i, K (y i) (y i) ≤ 4) (k : ℕ) :
    ‖∑ j : Fin N, ∑ i : Fin N, ζ^(i.val*j.val)*(K (x i) (y j):ℂ)^k‖ ≤
      L*N*4^k := by
  let w : (Fin N ⊕ Fin N) → V := Sum.elim x y
  obtain ⟨R,H⟩ := factored_power pos sym w k
  let a (t : Fin N ⊕ Fin N) (i : Fin N) := R t (.inl i)
  let b (t : Fin N ⊕ Fin N) (j : Fin N) := R t (.inr j)
  have eq (i j : Fin N) :
      (K (x i) (y j):ℂ)^k = ∑ t, (a t i:ℂ)*b t j := by
    have f : K (x i) (y j)^k = ∑ t, a t i * b t j := H (.inl i) (.inr j)
    exact_mod_cast f
  have nx : (∑ t, ∑ i, a t i ^ 2) ≤ (N:ℝ)*4^k := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin N, (4:ℝ)^k := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [a, sq]
        rw [← H]
        exact pow_le_pow_left₀ (pos _) (px i) _
      _ = _ := by simp
  have ny : (∑ t, ∑ j, b t j ^ 2) ≤ (N:ℝ)*4^k := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin N, (4:ℝ)^k := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [b, sq]
        rw [← H]
        exact pow_le_pow_left₀ (pos _) (py i) _
      _ = _ := by simp
  let T (t : Fin N ⊕ Fin N) := ∑ j : Fin N, ∑ i : Fin N,
    ζ^(i.val*j.val)*((a t i:ℂ)*b t j)
  have ss : (∑ j : Fin N, ∑ i : Fin N, ζ^(i.val*j.val)*(K (x i) (y j):ℂ)^k) = ∑ t, T t := by
    simp_rw [eq,Finset.mul_sum]
    dsimp only [T]
    rw [Finset.sum_comm (f := fun t j => ∑ i : Fin N, ζ^(i.val*j.val)*((a t i:ℂ)*b t j))]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have bnd (t : Fin N ⊕ Fin N) :
      2*‖T t‖ ≤ L*((∑ i, a t i^2)+(∑ j, b t j^2)) :=
    fourier_bilinear hr hu hl he (a t) (b t)
  have sb := Finset.sum_le_sum (s := Finset.univ) fun t _ => bnd t
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib] at sb
  rw [ss]
  linarith only [norm_sum_le Finset.univ T,sb,mul_le_mul_of_nonneg_left (add_le_add nx ny) hl.le]
end

-- Control the phase of a rational approximation to a circular arc

lemma slope_arctan {x : ℝ} (hx : 0 ≤ x) :
    x - x^3/3 ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  have lo : Monotone (fun y : ℝ => Real.arctan y - (y-y^3/3)) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun y => 1/(1+y^2) - (1-(3*y^2*1)/3))
    · intro y
      exact (Real.hasDerivAt_arctan y).sub ((hasDerivAt_id' y).sub
        (((hasDerivAt_id' y).pow 3).div_const 3))
    intro y
    change 0 ≤ 1/(1+y^2) - (1-(3*y^2*1)/3)
    field_simp
    nlinarith [sq_nonneg (y^2)]
  have hi : Monotone (fun y : ℝ => y-Real.arctan y) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y => 1 - 1/(1+y^2))
    · intro y
      exact (hasDerivAt_id' y).sub (Real.hasDerivAt_arctan y)
    intro y
    change 0 ≤ 1 - 1/(1+y^2)
    field_simp
    nlinarith
  have a := lo hx
  have b := hi hx
  norm_num at a b
  exact ⟨by linarith, by linarith⟩

lemma short_arc {z : ℝ} (hz : |z| ≤ 1/8) :
    |2*Real.pi*z - 2*Real.arctan (13*z/4)| ≤ 28/1000 := by
  have aux (x : ℝ) (h : 0 ≤ x) (u : x ≤ 1/8) :
      |2*Real.pi*x - 2*Real.arctan (13*x/4)| ≤ 28/1000 := by
    obtain ⟨a,b⟩ := slope_arctan (x := 13*x/4) (by positivity)
    have c : x^3 ≤ x/64 := by
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h u 2) h]
    rw [abs_le]
    constructor
    · linarith only [b,u,mul_le_mul_of_nonneg_right Real.pi_gt_d6.le h]
    linarith only [a,c,u,mul_le_mul_of_nonneg_right Real.pi_lt_d6.le h]
  rcases le_total 0 z with h|h
  · exact aux z h (le_trans (le_abs_self _) hz)
  have a := aux (-z) (by linarith) (le_trans (neg_le_abs _) hz)
  rw [mul_neg,mul_neg,neg_div,Real.arctan_neg,mul_neg,neg_sub_neg,abs_sub_comm] at a
  exact a

-- Integer polynomial tests after mapping the interval to a half-line

lemma horner_add (x : ℝ) :
    let val := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let add := fun (p q : List ℤ) (a b : ℤ) =>
      List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
    ∀ p q a b, val (add p q a b) = (a:ℝ)*val p + b*val q :=
  (bern_ops x 0 0).1

set_option maxHeartbeats 800000 in
lemma arc_move {k : ℤ} {x t : ℝ} (h : ((2*k-1:ℤ):ℝ)+((2*k+1:ℤ):ℝ)*t=(32+32*t)*x)
    (ht : 0 ≤ t) :
    let add := fun (p q : List ℤ) (a b : ℤ) =>
      List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
    let A := fun p => add p (0::p) 32 32
    let Z := fun p => add p (0::p) (2*k-1) (2*k+1)
    let step := fun (i : ℤ) (r : List ℤ × List ℤ) =>
      (A r.1,add (A r.1) (Z r.2) i 1)
    let move := fun p : List ℤ => (p.foldr step ([1],[])).2
    ∀ p, move p ≠ [] ∧ ((move p).all fun a => decide (a < 0)) = true →
      p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0 < 0 := by
  intro add A Z step move
  let val := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+t*v) 0
  let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
  have eq : ∀ p q a b, val (add p q a b) = (a:ℝ)*val p + b*val q := horner_add t
  have A0 (p) : val (A p) = (32+32*t)*val p := by
    dsimp only [A]
    rw [eq,show val (0::p) = (↑(0:ℤ):ℝ)+t*val p from rfl]
    push_cast
    ring
  have Z0 (p) : val (Z p) = (32+32*t)*x*val p := by
    dsimp only [Z]
    rw [eq,show val (0::p) = (↑(0:ℤ):ℝ)+t*val p from rfl,←h]
    push_cast
    ring
  have aux (p : List ℤ) :
      let r := p.foldr step ([1],[])
      0 < val r.1 ∧ val r.2 = val r.1*F p := by
    induction p with
    | nil => norm_num [val,F]
    | cons a p ih =>
      let r := p.foldr step ([1],[])
      obtain ⟨h0,h1⟩ := ih
      change 0 < val r.1 at h0
      change val r.2 = val r.1 * F p at h1
      change 0 < val (A r.1) ∧ val (add (A r.1) (Z r.2) a 1) = val (A r.1)*F (a::p)
      rw [eq (A r.1) (Z r.2) a 1,A0,Z0,h1,show F (a::p) = (a:ℝ)+x*F p from rfl]
      push_cast
      exact ⟨by positivity,by ring⟩
  intro p hp
  have he : val (move p) < 0 := bern_neg ht hp
  obtain ⟨a,b⟩ := aux p
  exact neg_of_mul_neg_right (b ▸ he) a.le

set_option maxHeartbeats 1800000 in
lemma arc_test {x : ℝ} {k : ℤ} (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ))
    (P Q : List ℤ) (q : ℤ) :
    let add := fun (p q : List ℤ) (a b : ℤ) =>
      List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
    let A := fun p => add p (0::p) 32 32
    let Z := fun p => add p (0::p) (2*k-1) (2*k+1)
    let step := fun (i : ℤ) (r : List ℤ × List ℤ) =>
      (A r.1,add (A r.1) (Z r.2) i 1)
    let move := fun p : List ℤ => (p.foldr step ([1],[])).2
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let V := fun p => add (0::p) p 416 (-26*k)
    let C := fun p => add p (V (V p)) 1024 (-1)
    let R := add P Q c s
    let I := add Q P c (-s)
    let D := add (C R) (V I) 1 64
    let E := add (C I) (V R) 1 (-64)
    let M := ([1000000] : List ℤ)
    let H := add M (V (V M)) 1024 1
    let test := fun (q : ℤ) => move (add (add H D 10 (-10)) E 1 (-q))
    test q ≠ [] ∧ ((test q).all fun a => decide (a < 0)) = true →
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' + q/10*E' := by
  intro add A Z step move c s V C R I D E M H test ok F v rr ii dd ee
  let t := (32*x-((2*k-1:ℤ):ℝ))/(((2*k+1:ℤ):ℝ)-32*x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le)
  have he : ((2*k-1:ℤ):ℝ)+((2*k+1:ℤ):ℝ)*t=(32+32*t)*x := by
    have et : t*(((2*k+1:ℤ):ℝ)-32*x) = 32*x-((2*k-1:ℤ):ℝ) :=
      div_mul_cancel₀ _ (sub_pos.mpr hi).ne'
    linarith only [et]
  have e : ∀ p r a b, F (add p r a b) = (a:ℝ)*F p + b*F r := horner_add x
  have ve (p) : F (V p) = (32*v)*F p := by
    rw [show V p = add (0::p) p 416 (-26*k) from rfl,e,
      show F (0::p) = (↑(0:ℤ):ℝ)+x*F p from rfl]
    dsimp only [v]
    push_cast
    ring
  have ce (p) : F (C p) = 1024*(1-v^2)*F p := by
    rw [show C p = add p (V (V p)) 1024 (-1) from rfl,e,ve,ve]
    push_cast
    ring
  have re : F R = rr := e P Q c s
  have ie : F I = ii := by
    dsimp only [I,ii]
    rw [e,Int.cast_neg]
    ring
  have de : F D = 1024*dd := by
    dsimp only [D,dd]
    rw [e,ce,ve,re,ie]
    push_cast
    ring
  have ee0 : F E = 1024*ee := by
    dsimp only [E,ee]
    rw [e,ce,ve,re,ie]
    push_cast
    ring
  have h0 : F H = 1024*1000000*(1+v^2) := by
    dsimp only [H]
    rw [e,ve,ve,show F M = 1000000 from by norm_num [M,F]]
    push_cast
    ring
  have a : F (add (add H D 10 (-10)) E 1 (-q)) < 0 :=
    arc_move he ht _ ok
  rw [e,e,h0,de,ee0] at a
  push_cast at a
  linarith only [a]

lemma arc_bool {l : List ℤ}
    (h : (!l.isEmpty && (l.all fun a => decide (a < 0))) = true) :
    l ≠ [] ∧ (l.all fun a => decide (a < 0)) = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨fun e => by rw [e] at a; contradiction,b⟩

set_option maxHeartbeats 1200000 in
lemma arc_piece {x : ℝ} {k l : ℤ} {n : ℕ} (a : l ≤ k) (b : k < l+n)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ))
    (checked :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let ok := fun (k : ℤ) (q : ℤ) =>
      let add := fun (p q : List ℤ) (a b : ℤ) =>
        List.zipWithAll (fun u v => a*u.getD 0 + b*v.getD 0) p q
      let A := fun p => add p (0::p) 32 32
      let Z := fun p => add p (0::p) (2*k-1) (2*k+1)
      let step := fun (i : ℤ) (r : List ℤ × List ℤ) =>
        (A r.1,add (A r.1) (Z r.2) i 1)
      let move := fun p : List ℤ => (p.foldr step ([1],[])).2
      let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
      let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
      let V := fun p => add (0::p) p 416 (-26*k)
      let C := fun p => add p (V (V p)) 1024 (-1)
      let R := add P Q c s
      let I := add Q P c (-s)
      let D := add (C R) (V I) 1 64
      let E := add (C I) (V R) 1 (-64)
      let M := ([1000000] : List ℤ)
      let H := add M (V (V M)) 1024 1
      let test := fun (q : ℤ) => move (add (add H D 10 (-10)) E 1 (-q))
      (! (test q).isEmpty && (test q).all fun a => decide (a < 0))
    (List.range (n : ℕ)).all (fun i => ok ((i:ℤ)+l) (-3) && ok ((i:ℤ)+l) 3) = true) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  intro P Q F v c s R I D E
  let j := (k-l).toNat
  have hj : j ∈ List.range n := List.mem_range.mpr (by dsimp [j]; omega)
  have eq : (j:ℤ)+l = k := by dsimp only [j]; omega
  have g := List.all_eq_true.mp checked j hj
  dsimp only at g
  rw [eq] at g
  obtain ⟨p,m⟩ := Bool.and_eq_true_iff.mp g
  constructor
  · have h := arc_test lo hi P Q (-3) (by
      exact arc_bool p)
    change (1000000:ℝ)*(1+v^2) ≤ D + (↑(-3:ℤ):ℝ)/10*E at h
    push_cast at h
    linarith
  have h := arc_test lo hi P Q 3 (by
    exact arc_bool m)
  change (1000000:ℝ)*(1+v^2) ≤ D + (↑(3:ℤ):ℝ)/10*E at h
  push_cast at h
  exact h

-- The real and imaginary parts of the degree-28 test on all 33 arcs

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_0 {x : ℝ} {k : ℤ} (a : -16 ≤ k) (b : k < -13)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_1 {x : ℝ} {k : ℤ} (a : -13 ≤ k) (b : k < -10)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_2 {x : ℝ} {k : ℤ} (a : -10 ≤ k) (b : k < -7)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_3 {x : ℝ} {k : ℤ} (a : -7 ≤ k) (b : k < -4)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_4 {x : ℝ} {k : ℤ} (a : -4 ≤ k) (b : k < -1)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_5 {x : ℝ} {k : ℤ} (a : -1 ≤ k) (b : k < 2)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_6 {x : ℝ} {k : ℤ} (a : 2 ≤ k) (b : k < 5)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_7 {x : ℝ} {k : ℤ} (a : 5 ≤ k) (b : k < 8)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_8 {x : ℝ} {k : ℤ} (a : 8 ≤ k) (b : k < 11)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_9 {x : ℝ} {k : ℤ} (a : 11 ≤ k) (b : k < 14)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
lemma rotation_10 {x : ℝ} {k : ℤ} (a : 14 ≤ k) (b : k < 17)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  exact arc_piece (n:=3) a (by omega) lo hi (by decide +kernel)

lemma arc_checked {x : ℝ} {k : ℤ} (a : -16 ≤ k) (b : k ≤ 16)
    (lo : (2*k-1:ℤ) ≤ 32*x) (hi : 32*x < (2*k+1:ℤ)) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+x*v) 0
    let v := (416*x-26*k)/32
    let c := (if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0)
    let s := (if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0)
    let R' := (c:ℝ)*F P+s*F Q
    let I' := (c:ℝ)*F Q-s*F P
    let D' := (1-v^2)*R'+2*v*I'
    let E' := (1-v^2)*I'-2*v*R'
    (1000000:ℝ)*(1+v^2) ≤ D' - 3/10*E' ∧
    (1000000:ℝ)*(1+v^2) ≤ D' + 3/10*E' := by
  by_cases h0 : k < -13
  · exact rotation_0 (by omega) h0 lo hi
  by_cases h1 : k < -10
  · exact rotation_1 (by omega) h1 lo hi
  by_cases h2 : k < -7
  · exact rotation_2 (by omega) h2 lo hi
  by_cases h3 : k < -4
  · exact rotation_3 (by omega) h3 lo hi
  by_cases h4 : k < -1
  · exact rotation_4 (by omega) h4 lo hi
  by_cases h5 : k < 2
  · exact rotation_5 (by omega) h5 lo hi
  by_cases h6 : k < 5
  · exact rotation_6 (by omega) h6 lo hi
  by_cases h7 : k < 8
  · exact rotation_7 (by omega) h7 lo hi
  by_cases h8 : k < 11
  · exact rotation_8 (by omega) h8 lo hi
  by_cases h9 : k < 14
  · exact rotation_9 (by omega) h9 lo hi
  exact rotation_10 (by omega) (by omega) lo hi

-- Apply the two polynomial bounds in the presence of rounding error

set_option maxHeartbeats 800000 in
lemma arc_offset (v z R I : ℝ) (hv : v = 13*z/4) (hz : |z| ≤ 1/8)
    (y : ℝ) (hy : |y| ≤ 41/1000) :
    let D := (1-v^2)*R+2*v*I
    let E := (1-v^2)*I-2*v*R
    (1000000:ℝ)*(1+v^2) ≤ D - 3/10*E →
    (1000000:ℝ)*(1+v^2) ≤ D + 3/10*E →
    950000 ≤ Real.cos (2*Real.pi*(z-y))*R + Real.sin (2*Real.pi*(z-y))*I := by
  intro D E a b
  let p := 2*Real.arctan v
  let t := 2*Real.pi*z - p - 2*Real.pi*y
  have ht : |t| ≤ 286/1000 := by
    have q := short_arc hz
    rw [←hv] at q
    have r : |2*Real.pi*y| ≤ 258/1000 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
      exact (mul_le_mul (show 2*Real.pi ≤ 629/100 by linarith [Real.pi_lt_d6]) hy
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact (abs_sub _ _).trans (by dsimp only [p];linarith only [q,r])
  have c : 958/1000 ≤ Real.cos t := by
    have z := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at z
    linarith only [z,Real.one_sub_sq_div_two_le_cos (x:=t)]
  have s := abs_le.mp (Real.abs_sin_le_abs.trans ht)
  have g := mul_le_mul_of_nonneg_left a
      (show 0 ≤ 3*Real.cos t-10*Real.sin t by linarith)
  have h := mul_le_mul_of_nonneg_left b
      (show 0 ≤ 3*Real.cos t+10*Real.sin t by linarith)
  have m := mul_le_mul_of_nonneg_right c (show 0 ≤ 1+v^2 by positivity)
  have vp : 0 < 1+v^2 := by positivity
  have pc : (1+v^2)*Real.cos p = 1-v^2 := by
    rw [show p = 2*Real.arctan v from rfl,Real.cos_two_mul,Real.cos_arctan,div_pow,
      Real.sq_sqrt vp.le]
    field_simp
    ring
  have ps : (1+v^2)*Real.sin p = 2*v := by
    rw [show p = 2*Real.arctan v from rfl,Real.sin_two_mul,Real.cos_arctan,Real.sin_arctan,
      mul_assoc (2:ℝ),div_mul_div_comm,←sq,Real.sq_sqrt vp.le]
    field_simp
  have w :
      (1+v^2)*(Real.cos (2*Real.pi*(z-y))*R+Real.sin (2*Real.pi*(z-y))*I) =
      Real.cos t*D + Real.sin t*E := by
    rw [show 2*Real.pi*(z-y)=p+t by dsimp [t];ring,Real.cos_add,Real.sin_add]
    dsimp only [D,E]
    linear_combination (Real.cos t*R+Real.sin t*I)*pc + (Real.cos t*I-Real.sin t*R)*ps
  apply le_of_mul_le_mul_left _ vp
  rw [w]
  linarith only [vp,g,h,m]

lemma quarter_phase (k : ℤ) :
    Real.cos (k*Real.pi/2) = (↑((if k%4=0 then (1:ℤ) else if k%4=2 then -1 else 0) : ℤ) : ℝ) ∧
    Real.sin (k*Real.pi/2) = (↑((if k%4=1 then (1:ℤ) else if k%4=3 then -1 else 0) : ℤ) : ℝ) := by
  have p : (k:ℝ)*Real.pi/2 = ((k%4:ℤ):ℝ)*Real.pi/2 + (↑(k/4:ℤ):ℝ)*(2*Real.pi) := by
    have h : (↑(k%4:ℤ):ℝ) + 4*(↑(k/4:ℤ):ℝ) = k := by
      exact_mod_cast Int.emod_add_mul_ediv k 4
    linear_combination -Real.pi/2*h
  rw [p,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  rcases show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega with e|e|e|e
  · norm_num [e]
  · norm_num [e,Real.sin_pi_div_two,Real.cos_pi_div_two]
  · rw [e,show (↑(2:ℤ):ℝ)*Real.pi/2=Real.pi by norm_num]
    norm_num
  rw [e,show (↑(3:ℤ):ℝ)*Real.pi/2=Real.pi+Real.pi/2 by norm_num;ring,
    Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  norm_num

set_option maxHeartbeats 1200000 in
lemma arc_value {d y : ℝ} (hd : |d| ≤ 4) (hy : |y| ≤ 41/1000) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun p : List ℤ => p.foldr (fun (z : ℤ) v => (z:ℝ)+(d/4)*v) 0
    950000 ≤ Real.cos (2*Real.pi*(d-y))*F P+Real.sin (2*Real.pi*(d-y))*F Q := by
  intro P Q F
  let k : ℤ := ⌊4*d+1/2⌋
  have ha : (k:ℝ) ≤ 4*d+1/2 := Int.floor_le _
  have hb : 4*d+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have a : -16 ≤ k := by
    by_contra! h
    have w : (k:ℝ) ≤ -17 := by exact_mod_cast (show k ≤ -17 by omega)
    linarith [(abs_le.mp hd).1]
  have b : k ≤ 16 := by
    have p : (k:ℝ) < 17 := by linarith [(abs_le.mp hd).2]
    have : k < 17 := by exact_mod_cast p
    omega
  let z := d-k/4
  let v := (416*(d/4)-26*k)/32
  have hv : v = 13*z/4 := by dsimp only [v,z];ring
  have hz : |z| ≤ 1/8 := by rw [abs_le];dsimp only [z];constructor <;> linarith
  obtain ⟨l,u⟩ := arc_checked (x:=d/4) a b (by push_cast;linarith) (by push_cast;linarith)
  let C : ℝ := Real.cos (k*Real.pi/2)
  let S : ℝ := Real.sin (k*Real.pi/2)
  have h := arc_offset v z (C*F P+S*F Q) (C*F Q-S*F P) hv hz y hy
  have g : 950000 ≤ Real.cos (2*Real.pi*(z-y))*(C*F P+S*F Q) +
      Real.sin (2*Real.pi*(z-y))*(C*F Q-S*F P) := by
    apply h
    · dsimp only [C,S]
      rw [(quarter_phase k).1,(quarter_phase k).2]
      exact l
    dsimp only [C,S]
    rw [(quarter_phase k).1,(quarter_phase k).2]
    exact u
  rw [show 2*Real.pi*(d-y)=k*Real.pi/2+2*Real.pi*(z-y) by dsimp only [z];ring,
    Real.cos_add,Real.sin_add]
  dsimp only [C,S] at g
  linarith only [g]

-- Fourier bound with the sum of absolute coefficients as constant

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)


include pos sym in
set_option maxHeartbeats 1800000 in
lemma polynomial_bound {N : ℕ} {ζ : ℂ} {L : ℝ}
    (hr : IsPrimitiveRoot ζ N) (hu : ‖ζ‖ = 1)
    (hl : 0 < L) (he : L^2 = N) (x y : Fin N → V)
    (px : ∀ i, K (x i) (x i) ≤ 4) (py : ∀ i, K (y i) (y i) ≤ 4) (p : List ℤ) :
    let F := fun (d : ℝ) (p : List ℤ) => p.foldr (fun (z : ℤ) v => (z:ℝ)+(d/4)*v) 0
    ‖∑ j : Fin N, ∑ i : Fin N, ζ^(i.val*j.val)*(F (K (x i) (y j)) p:ℂ)‖ ≤
      L*N*((p.map Int.natAbs).sum:ℝ) := by
  intro F
  let e (i j : Fin N) := K (x i) (y j)
  let d (i j : Fin N) : ℂ := (e i j:ℂ)/4
  let b (i j : Fin N) := ζ^(i.val*j.val)
  let s (p : List ℤ) (k : ℕ) := ∑ j, ∑ i, b i j*(d i j)^k*(F (e i j) p:ℂ)
  let t (k : ℕ) := ∑ j, ∑ i, b i j*(d i j)^k
  have tp (k) : ‖t k‖ ≤ L*N := by
    have h := power_bound pos sym hr hu hl he x y px py k
    dsimp only [t,b,d,e]
    simp only [div_pow,←mul_div_assoc,←Finset.sum_div,norm_div,norm_pow,
      show ‖(4:ℂ)‖ = 4 by norm_num]
    exact (div_le_iff₀ (by positivity)).mpr h
  have aux (p : List ℤ) (k : ℕ) : ‖s p k‖ ≤ L*N*((p.map Int.natAbs).sum:ℝ) := by
    induction p generalizing k with
    | nil => simp [s,F]
    | cons i p ih =>
      have m : s (i::p) k = t k*i + s p (k+1) := by
        dsimp only [s,t]
        rw [Finset.sum_mul,←Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul,←Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show F (e a j) (i::p) = (i:ℝ)+(e a j/4)*F (e a j) p from rfl,pow_succ]
        push_cast
        dsimp only [d]
        ring
      rw [m,List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ (ih _))
      rw [norm_mul, Complex.norm_intCast, Nat.cast_natAbs,Int.cast_abs]
      exact mul_le_mul_of_nonneg_right (tp _) (abs_nonneg _)
  have h := aux p 0
  simpa only [s,e,b,pow_zero,mul_one] using h
end

lemma wrapped_test {N : ℕ} (i j : Fin N) {d y : ℝ} (k : ℤ)
    (h : (i.val:ℝ)*j.val/N+d=y+k) (hd : |d| ≤ 4) (hy : |y| ≤ 41/1000) :
    let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
    let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
    let F := fun (d : ℝ) (p : List ℤ) => p.foldr (fun (z : ℤ) v => (z:ℝ)+(d/4)*v) 0
    950000 ≤ (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)/N)^(i.val*j.val)*
      ((F d P:ℂ)+Complex.I*(F d Q:ℂ))).re := by
  intro P Q F
  have ec : ((i.val:ℂ)*j.val/N+(d:ℂ))=(y:ℂ)+k := by
    have e := congrArg Complex.ofReal h
    push_cast at e
    exact e
  have eq : (↑(i.val*j.val):ℂ)*((2*(Real.pi:ℂ)*Complex.I)/N) =
      (↑(-(2*Real.pi*(d-y)):ℝ):ℂ)*Complex.I+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast
    linear_combination (2*(Real.pi:ℂ)*Complex.I)*ec
  rw [← Complex.exp_nat_mul,eq,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,
    Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add,add_zero,sub_zero,neg_mul,
    sub_neg_eq_add]
  exact arc_value hd hy

-- Rounding two sequences of powers in opposite directions

set_option maxHeartbeats 1200000 in
lemma fourier_grid {N : ℕ} (hn : (N:ℝ) = 81000000000000) :
    ∃ t : Fin N → ℝ, (∀ i, 1/1000 ≤ t i ∧ t i ≤ 1001/1000) ∧
      ∀ i j, ∃ a : ℤ, (N:ℝ)*t i*t j = (i.val:ℝ)*j.val/N+a := by
  let k : ℕ := 81000000000
  have pk : (k:ℝ) = (N:ℝ)/1000 := by rw [hn];norm_num [k]
  have pn : (0:ℝ) < N := by rw [hn]; norm_num
  let d (i : ℕ) := if i < k then (1:ℝ) else 0
  let a (i : ℕ) := (i:ℝ)/N
  let t (i : Fin N) := a i.val+d i.val
  have top (i : Fin N) : a i.val ≤ 1 := by
    apply (div_le_iff₀ pn).mpr
    rw [one_mul]
    exact_mod_cast i.isLt.le
  have sm (i : ℕ) (h : i < k) : a i ≤ 1/1000 := by
    dsimp only [a]
    rw [div_le_iff₀ pn]
    have g : (i:ℝ) ≤ k := by exact_mod_cast h.le
    rw [pk] at g
    linarith only [g]
  refine ⟨t,?_,?_⟩
  · intro i
    dsimp only [t,d]
    split
    next h =>
      have x : 0 ≤ a i.val := div_nonneg (Nat.cast_nonneg _) pn.le
      constructor <;> linarith [sm _ h]
    next h =>
      have x : (k:ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt h
      rw [add_zero]
      refine ⟨(le_div_iff₀ pn).mpr ?_, (top i).trans (by norm_num)⟩
      rw [pk] at x
      linarith only [x]
  · intro i j
    dsimp only [t,a,d]
    split <;> split
    · exact ⟨(i.val:ℤ)+j.val+N,by push_cast;field_simp;ring⟩
    · exact ⟨(j.val:ℤ),by push_cast;field_simp;ring⟩
    · exact ⟨(i.val:ℤ),by push_cast;field_simp;ring⟩
    exact ⟨0,by push_cast;field_simp;ring⟩

lemma quantized_powers {σ A : ℝ} (hs : 1 < σ) (pa : 0 < A) (ua : A ≤ 2)
    {L : ℝ} (hL : L = 9000000) {t : ℝ} (ht : 1/1000 ≤ t) :
    ∃ p q : ℕ, (L*t ≤ σ^p ∧ σ^p ≤ σ*(L*t)) ∧
      (A*σ^q ≤ L*t ∧ L*t ≤ σ*(A*σ^q)) := by
  have te : 2 ≤ L*t := by rw [hL];linarith
  obtain ⟨p,a,b⟩ := exists_nat_pow_near (by linarith : 1 ≤ L*t) hs
  obtain ⟨q,c,d⟩ := exists_nat_pow_near ((one_le_div pa).mpr (ua.trans te)) hs
  rw [pow_succ, mul_comm (σ^p) σ] at b
  rw [le_div_iff₀ pa] at c
  rw [div_lt_iff₀ pa,pow_succ] at d
  refine ⟨p+1,q,?_,?_,?_⟩
  · rw [pow_succ, mul_comm (σ^p) σ]
    exact ⟨b.le, mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ σ)⟩
  · linarith
  linarith

set_option maxHeartbeats 1200000 in
lemma product_phase_error {σ A t v L : ℝ} {N p q : ℕ}
    (hn : (N:ℝ) = 81000000000000) (hL : L = 9000000) (hs : 1 < σ) (hx : σ ≤ 1+1/2000000000000000)
    (pa : 0 < A) (ua : A ≤ 2)
    (ht : 1/1000 ≤ t ∧ t ≤ 1001/1000) (hv : 1/1000 ≤ v ∧ v ≤ 1001/1000)
    (hp : L*t ≤ σ^p ∧ σ^p ≤ σ*(L*t))
    (hq : A*σ^q ≤ L*v ∧ L*v ≤ σ*(A*σ^q)) :
    |(N:ℝ)*t*v-A*(σ^(p+q)+(σ⁻¹)^(p+q))| ≤ 41/1000 := by
  have vl : 1/1000000 ≤ t*v := by
    have h := mul_le_mul ht.1 hv.1 (by norm_num) (by linarith [ht.1])
    linarith
  have g : 0 < σ := by linarith
  have l : 0 < L := by rw [hL]; norm_num
  have square : L*L = (N:ℝ) := by rw [hn,hL];norm_num
  have s1 : (N:ℝ)*t*v ≤ σ*(A*σ^(p+q)) := by
    have h := mul_le_mul hp.1 hq.2
      (mul_nonneg l.le (by linarith [hv.1])) (pow_nonneg g.le p)
    rw [←square,pow_add]
    linarith only [h]
  have s2 : A*σ^(p+q) ≤ σ*((N:ℝ)*t*v) := by
    have h := mul_le_mul hp.2 hq.1 (by positivity)
      (mul_nonneg g.le (mul_nonneg l.le (by linarith [ht.1])))
    rw [←square,pow_add]
    linarith only [h]
  have s3 : 40000 ≤ A*σ^(p+q) := by
    rw [hn] at s1
    have t := mul_le_mul_of_nonneg_right hx (show 0 ≤ A*σ^(p+q) by positivity)
    linarith only [s1,vl,t]
  have s4 : A*(σ⁻¹)^(p+q) ≤ 1/10000 := by
    rw [inv_pow, ←div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < σ^(p+q))]
    have e := mul_le_mul_of_nonneg_right ua (show 0 ≤ σ^(p+q) by positivity)
    linarith
  have s5 : σ*((N:ℝ)*t*v) ≤ (N:ℝ)*t*v + 81/2000*(t*v) := by
    rw [hn]
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ t*v by linarith)]
  have vu : t*v ≤ 10021/10000 := by
    linarith only [mul_le_mul ht.2 hv.2 (by linarith [hv.1]) (by norm_num)]
  rw [abs_le]
  constructor
  · linarith only [s2,s4,s5,vu]
  have gg : (N:ℝ)*t*v-A*σ^(p+q) ≤ 81/2000*(t*v) := by
    rcases le_total ((N:ℝ)*t*v) (A*σ^(p+q)) with h|h
    · linarith only [h,vl]
    linarith only [s1,s5,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.le)]
  linarith only [gg,vu,show 0 < A*(σ⁻¹)^(p+q) by positivity]

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

include pos sym in
set_option maxHeartbeats 1600000 in
lemma exclude_grid {N : ℕ} {L : ℝ} (hn : (N:ℝ) = 81000000000000) (hL : L = 9000000)
    (x y : Fin N → V)
    (px : ∀ i, K (x i) (x i) ≤ 4) (py : ∀ i, K (y i) (y i) ≤ 4)
    (hh : ∀ i j : Fin N, ∃ y₀ : ℝ, ∃ k : ℤ,
      (i.val:ℝ)*j.val/N+K (x i) (y j) = y₀+k ∧ |y₀| ≤ 41/1000) : False := by
  have nz : N ≠ 0 := by intro h;rw [h] at hn;norm_num at hn
  let z := (2*(Real.pi:ℂ)*Complex.I)
  let ζ := Complex.exp (z/N)
  have u : ‖ζ‖ = 1 := by
    have h : z/(N:ℂ) = (↑(2*Real.pi/N:ℝ):ℂ)*Complex.I := by
      dsimp only [z]
      push_cast
      ring
    dsimp only [ζ]
    rw [h,Complex.norm_exp_ofReal_mul_I]
  have l : 0 < L := by rw [hL];norm_num
  have e : L^2 = (N:ℝ) := by rw [hL,hn]; norm_num
  let P := ([1007594,0,-250746754,0,8848029845,0,-103492668414,0,495307491340,0,-919523724206,0,145400538491,0,946557673982,0,0,0,0,0,-1156549398774,0,0,0,0,0,0,0,705696123068] : List ℤ)
  let Q := ([0,23743421,0,-1828986615,0,36180055446,0,-278861167477,0,936658254792,0,-1221542739694,0,0,0,825036459948,0,0,0,0,0,0,0,-386194474191,0,0,0,0,0] : List ℤ)
  let F := fun (d : ℝ) (p : List ℤ) => p.foldr (fun (z : ℤ) v => (z:ℝ)+(d/4)*v) 0
  let a (i j : Fin N) := K (x i) (y j)
  let T (i j : Fin N) := ζ^(i.val*j.val)*((F (a i j) P:ℂ)+Complex.I*(F (a i j) Q:ℂ))
  let S := ∑ j, ∑ i, T i j
  have h (i j : Fin N) : 950000 ≤ (T i j).re := by
    obtain ⟨y₀,k,hk,he⟩ := hh i j
    have hd : |a i j| ≤ 4 := by
      have hp := pos (x i+y j)
      have hm := pos (x i-y j)
      simp only [map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,sym (y j) (x i)] at hp hm
      dsimp only [a]
      rw [abs_le]
      constructor <;> linarith only [hp,hm,px i,py j]
    exact wrapped_test i j k hk hd he
  have lower : 950000*(N:ℝ)^2 ≤ S.re := by
    have c : (∑ _ : Fin N, ∑ _ : Fin N, (950000:ℝ)) ≤
        ∑ j, ∑ i, (T i j).re := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h i j
    dsimp only [S]
    simp only [Complex.re_sum]
    refine le_trans ?_ c
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  let W (p : List ℤ) := ∑ j, ∑ i, ζ^(i.val*j.val)*(F (a i j) p:ℂ)
  have w (p) : ‖W p‖ ≤ L*N*((p.map Int.natAbs).sum:ℝ) :=
    polynomial_bound pos sym (Complex.isPrimitiveRoot_exp _ nz) u l e x y px py p
  have sew : S = W P + Complex.I*W Q := by
    dsimp only [S,T,W]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have up : ‖S‖ ≤ L*N*8167953284052 := by
    rw [sew]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    refine (add_le_add (w _) (w _)).trans ?_
    rw [←mul_add,←Nat.cast_add,
      show (P.map Int.natAbs).sum+(Q.map Int.natAbs).sum = 8167953284052 from by decide +kernel]
    norm_num
  rw [hn,hL] at up
  rw [hn] at lower
  linarith only [lower,S.re_le_norm,up]
end

-- The quantitative gap for integral moments

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
   (pos : ∀ x, 0 ≤ K x x) (sym : ∀ x y, K x y = K y x)

include pos sym in
set_option maxHeartbeats 1600000 in
lemma slow_phase {N : ℕ} {L : ℝ} (hn : (N:ℝ) = 81000000000000) (hL : L = 9000000)
    {σ A : ℝ} {w : ℕ → V} {b : ℕ → ℤ}
    (hs : 1 < σ) (pa : 0 < A) (ua : A ≤ 2) (b0 : b 0 = 4)
    (ip : (∀ i j, K (w i) (w j) =
          let n := i-j+(j-i)
          (b n:ℝ)-A*(σ^n+(σ⁻¹)^n))) (hx : σ ≤ 1+1/2000000000000000) : False := by
  obtain ⟨t,bd,key⟩ := fourier_grid hn
  choose p q hp hq using fun i => quantized_powers hs pa ua hL (bd i).1
  let M := Finset.univ.sup p
  let x (i : Fin N) := w (M-p i)
  let y (j : Fin N) := w (M+q j)
  have diag (a : ℕ) : K (w a) (w a) ≤ 4 := by
    rw [ip]
    simp only [Nat.sub_self,zero_add,b0,pow_zero,Int.cast_ofNat]
    linarith
  refine exclude_grid pos sym hn hL x y (fun i => diag _) (fun j => diag _) ?_
  intro i j
  let d := (N:ℝ)*t i*t j-A*(σ^(p i+q j)+(σ⁻¹)^(p i+q j))
  have err := product_phase_error hn hL hs hx pa ua (bd i) (bd j) (hp i) (hq j)
  obtain ⟨a,ha⟩ := key i j
  have u : p i ≤ M := Finset.le_sup (f := p) (Finset.mem_univ _)
  have xy : K (x i) (y j) = (b (p i+q j):ℝ)-A*(σ^(p i+q j)+(σ⁻¹)^(p i+q j)) := by
    dsimp only [x,y]
    rw [ip]
    dsimp only
    rw [show M-p i-(M+q j)+(M+q j-(M-p i))=p i+q j by omega]
  have eq : (i.val:ℝ)*j.val/N+K (x i) (y j) = d+(↑(b (p i+q j)-a):ℝ) := by
    rw [xy,Int.cast_sub]
    dsimp only [d]
    linarith
  exact ⟨d,_,eq,err⟩

include pos sym in
theorem integral_kernel_gap {σ A : ℝ} {w : ℕ → V} {b : ℕ → ℤ}
    (hs : 1 < σ) (pa : 0 < A) (ua : A ≤ 2) (b0 : b 0 = 4)
    (ip : (∀ i j, K (w i) (w j) =
          let n := i-j+(j-i)
          (b n:ℝ)-A*(σ^n+(σ⁻¹)^n))) : 1+1/2000000000000000 < σ :=
  lt_of_not_ge (slow_phase pos sym
    (N := 81000000000000) (L := 9000000) (by norm_num) rfl hs pa ua b0 ip)
end

set_option maxHeartbeats 1200000 in
theorem pisot_gap {θ σ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0) :
    1+1/2000000000000000 < σ := by
  by_contra! hx
  have ps : 0 < σ := by linarith
  have sl : 2 < σ+σ⁻¹ := by
    apply lt_of_mul_lt_mul_left _ ps.le
    rw [mul_add, mul_inv_cancel₀ ps.ne']
    linarith [sq_pos_of_pos (sub_pos.mpr hs)]
  have hu : σ+σ⁻¹ < 3 := by linarith [inv_lt_one_of_one_lt₀ hs]
  have nz : (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff ≠ 0 := by
    obtain ⟨f,b,K,v,W,h0,h1,b0,bf,_,pos,sym,ip,ww,w0,w1,_,_,cm,_⟩ := moment_bridge h e hs sl hu hz
    have ne := separated h e hs sl hu hz
    obtain ⟨d,_,lo,_⟩ := short_limits pos sym h0 h1 b0 bf ip h.2.1 sl ne ww w0 w1
    have a := bf 0
    norm_num at a
    intro he
    have eq : b 1 = -4 := by omega
    rw [eq] at lo
    push_cast at lo
    linarith [mul_pos (sub_pos.mpr h.2.1) d]
  obtain ⟨K,w,b,A,pos,sym,b0,pa,ua,ip⟩ := positive_remainder h e hs sl hu hz nz
  exact hx.not_gt (integral_kernel_gap pos sym hs pa ua b0 ip)

-- Changing the source Pisot polynomial when m = 2

lemma reverse_back {p : ℤ[X]} (hn : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  rw [reverse,reverse_natDegree,natTrailingDegree_eq_zero.mpr (Or.inr hn),tsub_zero,
    reverse,reflect_reflect]

lemma turn_reflect {p : ℤ[X]} (hp : p.Monic)
    (e : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (m : p.coeff 0*p.coeff 1-p.nextCoeff = 2) :
    let Y := (2-X^2)*p.reverse-(1-X-X^2)*(C (p.coeff 0)*p)
    let W := reflect (2+p.natDegree) Y
    Y.natDegree ≤ 2+p.natDegree ∧ Y.coeff 0 = 1 ∧
    W=(2*X^2-1)*p+C (p.coeff 0)*((1+X-X^2)*p.reverse) ∧
    W.coeff 0 = 0 ∧ W.coeff 1 = -p.coeff 0 ∧
    -p.coeff 0*W.coeff 2-Y.coeff 1 = p.coeff 0*p.coeff 2-p.reverse.coeff 2-2*p.nextCoeff := by
  intro Y W
  have a : (2-X^2:ℤ[X]).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (by simp)
  have b : (1-X-X^2:ℤ[X]).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by simp)
    exact (natDegree_sub_le _ _).trans (by simp)
  have c : (C (p.coeff 0)*p).natDegree ≤ p.natDegree := natDegree_C_mul_le _ _
  have r := reverse_natDegree_le p
  have ha : reflect 2 (2-X^2:ℤ[X]) = 2*X^2-1 := by
    have z : reflect 2 (X^2:ℤ[X]) = 1 := by
      rw [sq,show 2=(1:ℕ)+1 from rfl,reflect_mul _ _ (by simp) (by simp),reflect_one_X,one_mul]
    rw [reflect_sub,z,show (2:ℤ[X])=1+1 by norm_num,reflect_add,reflect_one]
    ring
  have hb : reflect 2 (1-X-X^2:ℤ[X]) = X^2-X-1 := by
    have h : reflect 2 (X:ℤ[X]) = X := by
      rw [← one_mul (X:ℤ[X]),show 2=(1:ℕ)+1 from rfl,
        reflect_mul _ _ (by simp) (by simp),reflect_one_X,reflect_one,pow_one,mul_one,one_mul]
    rw [reflect_sub,reflect_sub,reflect_one,h]
    congr 1
    rw [sq,show 2=(1:ℕ)+1 from rfl,reflect_mul _ _ (by simp) (by simp),reflect_one_X,one_mul]
  have hw : W=(2*X^2-1)*p+C (p.coeff 0)*((1+X-X^2)*p.reverse) := by
    dsimp only [W,Y]
    rw [reflect_sub,reflect_mul _ _ a r,reflect_mul _ _ b c,ha,hb,reflect_C_mul,
      show reflect p.natDegree p.reverse = p from reflect_reflect]
    change _ - _*(C _ *p.reverse) = _
    ring
  refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add a r))
    (natDegree_mul_le.trans (Nat.add_le_add b c))), ?_, hw, ?_⟩
  · dsimp only [Y]
    rw [coeff_zero_eq_eval_zero]
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one,←coeff_zero_eq_eval_zero,
      coeff_zero_reverse,hp.leadingCoeff,coeff_ofNat_zero]
    rcases e with h|h <;> norm_num [h]
  rw [hw]
  dsimp only [Y]
  simp only [sub_mul,add_mul,mul_assoc,one_mul,two_mul,coeff_sub,coeff_add,coeff_C_mul,
    sq,coeff_X_mul,coeff_X_mul_zero,coeff_zero_reverse,hp.leadingCoeff,coeff_one_reverse]
  rcases e with h|h <;> rw [h] at m ⊢ <;> simp <;> omega

lemma turn_form {p : ℤ[X]} (hp : p.Monic)
    (e : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (m : p.coeff 0*p.coeff 1-p.nextCoeff = 2) :
    let Y := (2-X^2)*p.reverse-(1-X-X^2)*(C (p.coeff 0)*p)
    ∃ R : ℤ[X], R.Monic ∧ R.coeff 0 = -p.coeff 0 ∧ R.reverse = Y ∧
      R.coeff 0*R.coeff 1-R.nextCoeff = p.coeff 0*p.coeff 2-p.reverse.coeff 2-2*p.nextCoeff ∧
      X*R+C (R.coeff 0)*R.reverse = (X-1)*(X*p+C (p.coeff 0)*p.reverse) := by
  intro Y
  let W := reflect (2+p.natDegree) Y
  obtain ⟨a,b,h,zero,w1,nxt⟩ := turn_reflect hp e m
  have c : W.coeff (2+p.natDegree) = 1 := by
    dsimp only [W]
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
    exact b
  have nd : W.natDegree = 2+p.natDegree := le_antisymm
      (natDegree_reflect_le.trans (max_le le_rfl a))
      (le_natDegree_of_ne_zero (by rw [c];decide))
  have ne : W ≠ 0 := by intro q;rw [q,coeff_zero] at c;contradiction
  let R := W.divX
  have wr : X*R = W := by
    have e := X_mul_divX_add W
    rw [show W.coeff 0=0 from zero,map_zero,add_zero] at e
    exact e
  have rm : R.Monic := by
    apply monic_X.of_mul_monic_left
    rw [wr]
    exact show W.coeff W.natDegree=1 by rw [nd,c]
  have ry : R.reverse = Y := by
    rw [← reverse_X_mul,wr,reverse,nd]
    exact reflect_reflect
  have rc : R.coeff 0 = -p.coeff 0 := by
    rw [←coeff_X_mul,wr]
    exact w1
  refine ⟨R,rm,rc,ry,?_,?_⟩
  · rw [rc,←coeff_one_reverse,ry,← coeff_X_mul R 1,wr]
    exact nxt
  rw [wr,rc,ry,show W=_ from h]
  dsimp only [Y]
  rcases e with he|he <;> rw [he] <;> simp <;> ring

lemma no_short_root {θ : ℝ} (ht : IsPisot θ)
    (hc : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    {z : ℝ} (hl : 0 ≤ z) (hu : z < θ⁻¹) (hz : aeval z (minpoly ℤ θ) = 0) : False := by
  classical
  let p := minpoly ℤ θ
  have ht1 := ht.2.1
  have ht0 : 0 < θ := by linarith
  have hi : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
  obtain ⟨l, hl0, he⟩ := lift_fac ht
  have hm : (z:ℂ) ∈ l := by
    have h : eval (z:ℂ) (p.map (algebraMap ℤ ℂ)) = 0 := by rw [evalCM, hz, Complex.ofReal_zero]
    rw [he, eval_mul, eval_sub, eval_X, eval_C] at h
    apply stable_member
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr
      (Complex.ofReal_injective.ne (hu.trans (hi.trans ht1)).ne))
  let t := l.erase (z:ℂ)
  have hh : p.map (algebraMap ℤ ℂ) = (X-C (θ:ℂ)) * (X-C (z:ℂ)) *
      ((t.map fun a => X-C a).prod) := by
    conv_lhs => rw [he, ← Multiset.cons_erase hm, Multiset.map_cons, Multiset.prod_cons]
    rw [mul_assoc]
  have hzero : eval 0 (p.map (algebraMap ℤ ℂ)) = (p.coeff 0:ℂ) := by rw [←coeff_zero_eq_eval_zero,coeff_map];rfl
  have n : ‖eval 0 (p.map (algebraMap ℤ ℂ))‖ = 1 := by
    rw [hzero]
    rcases hc with h|h <;> simp [p,h]
  have a := (stable_product t (fun _ h => hl0 _ (Multiset.mem_of_mem_erase h))).1
  have b : θ*z < 1 := by
    rw [mul_comm,←lt_div_iff₀ ht0,one_div]
    exact hu
  rw [hh,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,zero_sub,zero_sub,
    norm_mul,norm_mul,norm_neg,norm_neg,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ht0,abs_of_nonneg hl] at n
  exact (b.not_ge (by linarith only [n,mul_le_mul_of_nonneg_left a (mul_nonneg ht0.le hl)]))

lemma turn_root {θ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (m : (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff = 2)
    (b : 1839 ≤ 1000*θ) (np : aeval θ⁻¹ (minpoly ℤ θ) ≠ 0) :
    let p := minpoly ℤ θ
    let Y := (2-X^2)*p.reverse-(1-X-X^2)*(C (p.coeff 0)*p)
    ∃ t : ℝ, 0 < t ∧ t < θ⁻¹ ∧ aeval t Y = 0 := by
  intro p Y
  let u := θ⁻¹
  have ht : 0 < θ := by linarith
  have pu : 0 < u := inv_pos.mpr ht
  have hu : u < 3/5 := by
    rw [show u = 1/θ from (one_div θ).symm,div_lt_iff₀ ht]
    linarith
  have h0 : aeval (0:ℝ) p = (p.coeff 0:ℝ) := by
    rw [aeval_def,←eval_map,←coeff_zero_eq_eval_zero,coeff_map];rfl
  have p0 : (0:ℝ) < (p.coeff 0:ℝ)*aeval u p := by
    by_contra! h0u
    have c : Continuous (fun x : ℝ => (p.coeff 0:ℝ)*aeval x p) :=
      continuous_const.mul p.continuous_aeval
    obtain ⟨x,⟨a,d⟩,v⟩ := intermediate_value_Icc' pu.le c.continuousOn
      (show (0:ℝ) ∈ Set.Icc ((p.coeff 0:ℝ)*aeval u p) ((p.coeff 0:ℝ)*aeval 0 p) from
        ⟨h0u,by rw [h0];exact mul_self_nonneg _⟩)
    have nz : (p.coeff 0:ℝ) ≠ 0 := by rcases e with t|t <;> norm_num [p,t]
    have f := (mul_eq_zero.mp v).resolve_left nz
    rcases d.eq_or_lt with d|d
    · rw [d] at f
      exact np f
    exact no_short_root h e a d f
  have B : aeval u p.reverse = 0 :=
    (mul_eq_zero.mp ((reverse_point ht.ne' p).trans (minpoly.aeval _ _))).resolve_right
      (pow_ne_zero _ ht.ne')
  have neg : aeval u Y < 0 := by
    dsimp only [Y]
    rw [map_sub,map_mul,B,mul_zero,zero_sub,map_mul,map_mul,aeval_C,neg_lt_zero]
    apply mul_pos _ p0
    rw [map_sub,map_sub,map_one,aeval_X,map_pow,aeval_X]
    nlinarith
  have po : 0 < aeval (0:ℝ) Y := by
    have c : Y.coeff 0 = 1 := (turn_reflect (minpoly.monic h.1) e m).2.1
    rw [aeval_def,←eval_map,←coeff_zero_eq_eval_zero,coeff_map,c,map_one]
    norm_num
  obtain ⟨t,⟨a,d⟩,v⟩ := intermediate_value_Ioo' pu.le Y.continuous_aeval.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (aeval u Y) (aeval (0:ℝ) Y) from ⟨neg,po⟩)
  exact ⟨t,a,d,v⟩

-- A second form with at most one negative direction

lemma turn_base {θ : ℝ} (hp : IsPisot θ) (S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))) (hs : ∀ L p, S L p = L (X*p)) :
    let p := minpoly ℤ θ
    let A := p.map (algebraMap ℤ ℂ)
    let B := p.reverse.map (algebraMap ℤ ℂ)
    ∃ (G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)) (T : ℂ[X]),
      (∀ L M, G L M = conj (G M L)) ∧
      (∀ L M, G L M - G (S L) (S M) = L B * conj (M B) - L A * conj (M A)) ∧
      (∀ L, L T = 0 → 0 ≤ (G L L).re) := by
  classical
  obtain ⟨l, hl, pe⟩ := lift_fac hp
  let R := (l.map fun x => X-C x).prod
  let T := R.reverse.map (starRingEnd ℂ)
  obtain ⟨g,gp,gs,gt⟩ := stable_kernel _ hl S hs
  obtain ⟨G,gt',ge⟩ := kernel_step θ R T S hs g gt
  have br : (minpoly ℤ θ).reverse.map (algebraMap ℤ ℂ) = (1-C (conj (θ:ℂ))*X)*T := by
    have r : (minpoly ℤ θ).reverse.map (algebraMap ℤ ℂ) = ((minpoly ℤ θ).map (algebraMap ℤ ℂ)).reverse.map
        (starRingEnd ℂ) := by
      rw [reverse,reverse,(minpoly.monic hp.1).natDegree_map,reflect_map,
        Polynomial.map_map]
      congr 1
      ext z
      simp
    rw [r,pe,reverse_mul_of_domain,Polynomial.map_mul,rev_linear_factor]
  refine ⟨G,T,?_,?_,?_⟩
  · intro L M
    rw [ge,ge,gs]
    simp only [map_add,map_mul,map_sub,map_one,starRingEnd_self_apply]
    ring
  · rw [br,pe]
    exact gt'
  · intro L h
    rw [ge,h,mul_zero,zero_mul,add_zero]
    exact gp _

lemma turn_plus {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)} {S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))} {A T : ℂ[X]}
    (gs : ∀ L M, G L M = conj (G M L)) (gp : ∀ L, L T=0 → 0 ≤ (G L L).re)
    (hs : ∀ L p, S L p = L (X*p)) :
    ∃ (K : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)) (W : ℂ[X]),
      (∀ L M, K L M = conj (K M L)) ∧
      (∀ L, L W = 0 → Complex.normSq (L A)+Complex.normSq (L A+S L A) ≤ (K L L).re) ∧
      (∀ L, K L L = G (L+L-S (S L)) (L+L-S (S L)) + L A * conj (L A) +
        (L A+S L A) * conj (L A+S L A)) := by
  let D : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)) := LinearMap.id + LinearMap.id - S.comp S
  let K : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ) := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun L M => G (D L) (D M) + L A * conj (M A) +
      (L A+S L A) * conj (M A+S M A))
    (by
      intros
      simp only [map_add,LinearMap.add_apply]
      ring)
    (by
      intros
      simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring)
    (by
      intros
      simp only [map_add,LinearMap.add_apply]
      ring)
    (by
      intros
      simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,map_mul,map_add]
      ring)
  refine ⟨K,(T+T-X*(X*T)),?_,?_,fun L => rfl⟩
  · intro L M
    change G (L+L-S (S L)) (M+M-S (S M)) + L A*conj (M A) + (L A+S L A)*conj (M A+S M A) =
      conj (G (M+M-S (S M)) (L+L-S (S L)) + M A*conj (L A) + (M A+S M A)*conj (L A+S L A))
    rw [gs]
    simp only [map_add,map_mul,starRingEnd_self_apply]
    ring
  intro L h
  have z : (L+L-S (S L)) T = 0 := by
    simp only [map_sub,map_add,←hs] at h
    exact h
  change _ ≤ (G (L+L-S (S L)) (L+L-S (S L)) + L A*conj (L A) +
    (L A+S L A)*conj (L A+S L A)).re
  rw [Complex.mul_conj,Complex.mul_conj,Complex.add_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re]
  linarith only [gp _ z]

set_option maxHeartbeats 1400000 in
lemma turn_kernel {θ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1) (S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))) (hs : ∀ L p, S L p=L (X*p)) :
    let p := minpoly ℤ θ
    let A := p.map (algebraMap ℤ ℂ)
    let Y := ((2-X^2)*p.reverse-(1-X-X^2)*(C (p.coeff 0)*p)).map (algebraMap ℤ ℂ)
    ∃ (G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)) (T : ℂ[X]),
      (∀ L M, G L M = conj (G M L)) ∧
      (∀ L, L T = 0 → Complex.normSq (L A)+Complex.normSq (L A+S L A) ≤ (G L L).re) ∧
      (∀ L, L Y = 0 → (G L L).re - (G (S L) (S L)).re =
      -Complex.normSq (L A - S (S L) A)) := by
  intro p A Y
  let B := p.reverse.map (algebraMap ℤ ℂ)
  obtain ⟨g,T,sym,gt,gp⟩ := turn_base h S hs
  obtain ⟨G,W,sy,pos,ge⟩ := turn_plus (A:=A) sym gp hs
  refine ⟨G,W,sy,pos,?_⟩
  intro L v
  let U := L+L-S (S L)
  have su : S U = S L+S L-S (S (S L)) := by dsimp [U];rw [map_sub,map_add]
  have m : U B = (p.coeff 0:ℂ)*(L A-S L A-S (S L) A) := by
    have y : Y = (2-X^2)*B-C (p.coeff 0:ℂ)*((1-X-X^2)*A) := by
      dsimp only [Y,A,B]
      simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,
        Polynomial.map_ofNat,Polynomial.map_mul,Polynomial.map_C,
        show ((algebraMap ℤ ℂ)) (p.coeff 0) = (p.coeff 0:ℂ) from rfl]
      ring
    rw [y, map_sub,←smul_eq_C_mul,map_smul,smul_eq_mul,sub_eq_zero] at v
    simp only [sub_mul,sq,mul_assoc,two_mul,one_mul,map_add,map_sub,←hs] at v
    exact v
  have x := gt U U
  change g U U-g (S U) (S U)=U B*conj (U B)-U A*conj (U A) at x
  rw [m,su,show U A=L A+L A-S (S L) A from rfl] at x
  have w : G L L-G (S L) (S L) =
      -((L A-S (S L) A)*conj (L A-S (S L) A)) := by
    rw [ge,ge]
    change g U U + _ + _ - _ = _
    rw [sub_eq_iff_eq_add.mp x]
    rcases e with h0|h0 <;> rw [show p.coeff 0 = _ from h0] <;>
      simp only [Int.cast_neg,Int.cast_one,map_add,map_sub,map_mul,map_one,map_neg] <;> ring
  rw [Complex.mul_conj] at w
  rw [← Complex.sub_re,w,Complex.neg_re,Complex.ofReal_re]

-- The eigenvector and possible Jordan vector at t

section
variable {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)} {S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))} {A T Y : ℂ[X]}
    (gs : ∀ L M, G L M = conj (G M L))
    (pos : ∀ L, L T = 0 → Complex.normSq (L A)+Complex.normSq (L A+S L A) ≤ (G L L).re)
    (neg : ∀ L, L Y = 0 → (G L L).re - (G (S L) (S L)).re =
      -Complex.normSq (L A - S (S L) A))

lemma gscale (M : (ℂ[X] →ₗ[ℂ] ℂ)) (z : ℂ) :
    (G (z • M) (z • M)).re = Complex.normSq z * (G M M).re := by
  rw [G.map_smul,LinearMap.smul_apply,map_smulₛₗ,smul_eq_mul,smul_eq_mul,← mul_assoc,
    Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

include gs in
lemma gmix {M E : (ℂ[X] →ₗ[ℂ] ℂ)} (h : G M E = 0) (z w : ℂ) :
    (G (z • M + w • E) (z • M + w • E)).re =
      Complex.normSq z * (G M M).re + Complex.normSq w * (G E E).re := by
  have off : G (z • M) (w • E) = 0 := by
    rw [G.map_smul,LinearMap.smul_apply,map_smulₛₗ,h,smul_zero,smul_zero]
  have off' : G (w • E) (z • M) = 0 := by rw [gs,off,map_zero]
  rw [map_add G,LinearMap.add_apply,map_add,map_add,off,off',zero_add,add_zero,
    Complex.add_re,gscale,gscale]

include gs neg in
lemma gplane {E M : (ℂ[X] →ₗ[ℂ] ℂ)} {z t a : ℂ} (et : S E = t • E) (hz : ‖z‖ < 1)
    (em : (G E E).re < 0) (ey : E Y = 0) (my : M Y = 0) (ms : S M = z • M + a • E) :
    (G M M).re ≤ 0 := by
  have ne : G E E ≠ 0 := by intro h;rw [h,Complex.zero_re] at em;exact (lt_irrefl _ em)
  let c := G M E / G E E
  let L := M - c • E
  have ly : L Y = 0 := by simp [L,my,ey]
  have le : G L E = 0 := by
    dsimp only [L,c]
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      div_mul_cancel₀ _ ne,sub_self]
  let b := a-c*t+z*c
  have ls : S L = z • L + b • E := by
    dsimp only [L,b]
    rw [map_sub,map_smul,ms,et,smul_sub,add_smul,sub_smul,smul_smul,smul_smul]
    abel
  have p := neg L ly
  rw [ls,gmix gs le] at p
  have f : 0 < 1-Complex.normSq z := by
    rw [←Complex.sq_norm]
    nlinarith [norm_nonneg z]
  have a : (G L L).re ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ f
    linarith only [p,Complex.normSq_nonneg (L A-S (z • L + b • E) A),
      mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg b) em.le]
  have h := gmix gs le 1 c
  rw [one_smul,show L+c • E=M from sub_add_cancel _ _,map_one,one_mul] at h
  rw [h]
  exact add_nonpos a (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) em.le)
end

section
variable {G : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] ℂ)} {S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ))} {A T Y : ℂ[X]}
    (gs : ∀ L M, G L M = conj (G M L))
    (pos : ∀ L, L T = 0 → Complex.normSq (L A)+Complex.normSq (L A+S L A) ≤ (G L L).re)
    (neg : ∀ L, L Y = 0 → (G L L).re - (G (S L) (S L)).re =
      -Complex.normSq (L A - S (S L) A))

include gs pos neg in
lemma turn_depend {E M : (ℂ[X] →ₗ[ℂ] ℂ)} {z t a : ℂ} (et : S E = t • E) (hz : ‖z‖ < 1)
    (em : (G E E).re < 0) (ey : E Y = 0) (my : M Y = 0) (ms : S M = z • M + a • E) :
    S M A = t * M A := by
  have h : E T ≠ 0 := by
    intro h
    exact em.not_ge ((add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).trans
      (pos E h))
  let c := M T / E T
  let L := M - c • E
  have lt' : L T = 0 := by
    change M T-M T/E T*E T = 0
    rw [div_mul_cancel₀ _ h, sub_self]
  have ly : L Y = 0 := by simp [L,my,ey]
  have ls : S L = z • L + (a-c*t+z*c) • E := by
    dsimp only [L]
    rw [map_sub,map_smul,ms,et,smul_sub,add_smul,sub_smul,smul_smul,smul_smul]
    abel
  have r := (pos L lt').trans (gplane gs neg et hz em ey ly ls)
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mp
    (le_antisymm r (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
  have c1 := Complex.normSq_eq_zero.mp u
  have c2 := Complex.normSq_eq_zero.mp v
  rw [c1,zero_add] at c2
  dsimp only [L] at c1 c2
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,et] at c1 c2
  linear_combination c2 - t*c1

include neg in
lemma turn_norm {z : ℂ} {E : (ℂ[X] →ₗ[ℂ] ℂ)} (et : S E = z • E) (ey : E Y = 0) :
    (1-Complex.normSq z)*(G E E).re = -Complex.normSq ((1-z^2)*E A) := by
  have h := neg E ey
  rw [et,gscale,map_smul,et,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  rw [sub_mul,one_mul,show (1-z^2)*E A = E A - z*(z*E A) by ring]
  exact h
end

lemma crev {x : ℂ} (hx : x ≠ 0) (p : ℤ[X]) :
    eval x⁻¹ (p.reverse.map (algebraMap ℤ ℂ))*x^p.natDegree = eval x (p.map (algebraMap ℤ ℂ)) := by
  let := invertibleOfNonzero hx
  simpa only [invOf_eq_inv,eval₂_eq_eval_map] using eval₂_reverse_mul_pow (algebraMap ℤ ℂ) x p

lemma turn_nonzero {θ : ℝ} (h : IsPisot θ) (np : aeval θ⁻¹ (minpoly ℤ θ) ≠ 0) :
    let p := minpoly ℤ θ
    let A := p.map (algebraMap ℤ ℂ)
    let Y := ((2-X^2)*p.reverse-(1-X-X^2)*(C (p.coeff 0)*p)).map (algebraMap ℤ ℂ)
    ∀ z : ℂ, ‖z‖ ≤ 1 → eval z Y = 0 → eval z A ≠ 0 := by
  intro p A Y z sz yz az
  have a1 : aeval z p = 0 := by rw [aeval_def,eval₂_eq_eval_map];exact az
  have hn : 2-z^2 ≠ 0 := by
    intro he
    have r := congrArg norm (sub_eq_zero.mp he)
    rw [Complex.norm_ofNat,norm_pow] at r
    nlinarith [norm_nonneg z]
  have bz : eval z (p.reverse.map (algebraMap ℤ ℂ)) = 0 := by
    dsimp only [Y] at yz
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,eval_sub,
      eval_mul,eval_sub,eval_ofNat,eval_pow,eval_X,eval_mul,eval_mul,az,mul_zero,mul_zero,
      sub_zero] at yz
    exact (mul_eq_zero.mp yz).resolve_left hn
  have nz : z ≠ 0 := by
    rintro rfl
    rw [←coeff_zero_eq_eval_zero,coeff_map,coeff_zero_reverse,(minpoly.monic h.1).leadingCoeff,
      map_one] at bz
    exact one_ne_zero bz
  have iz : aeval z⁻¹ p = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,←crev (inv_ne_zero nz) p,inv_inv,bz,zero_mul]
  have tz : z⁻¹ = (θ:ℂ) := by
    by_contra ne
    have u := h.2.2 _ iz ne
    rw [norm_inv] at u
    exact (not_lt_of_ge (one_le_inv₀ (norm_pos_iff.mpr nz) |>.mpr sz)) u
  have u : z = (↑(θ⁻¹:ℝ):ℂ) := by rw [Complex.ofReal_inv,←tz,inv_inv]
  dsimp only [A] at az
  rw [u,evalCM,Complex.ofReal_eq_zero] at az
  exact np az

set_option maxHeartbeats 1200000 in
lemma turn_disk {θ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1) (np : aeval θ⁻¹ (minpoly ℤ θ) ≠ 0)
    {t : ℝ} (pt : 0 < t) (ht : t < 1) :
    let p := minpoly ℤ θ
    let Y := ((2-X^2)*p.reverse-(1-X-X^2)*(C (p.coeff 0)*p)).map (algebraMap ℤ ℂ)
    eval (t:ℂ) Y = 0 →
    (∀ z : ℂ, ‖z‖ ≤ 1 → eval z Y = 0 → z=t ∨ z^2=1) ∧ eval (t:ℂ) (derivative Y) ≠ 0 := by
  intro p Y ey
  let S : ((ℂ[X] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ)) :=
    { toFun := fun L => L.comp (LinearMap.mulLeft ℂ X)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sh : ∀ M t, S M t = M (X*t) := fun _ _ => rfl
  let A := p.map (algebraMap ℤ ℂ)
  let E := leval (t:ℂ)
  obtain ⟨G,T,sy,pos,neg⟩ := turn_kernel h e S sh
  have se : S E = (t:ℂ) • E := eval_shift sh _
  have sn : ‖(t:ℂ)‖ < 1 := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt]
  have ea : E A ≠ 0 := turn_nonzero h np _ sn.le ey
  have em : (G E E).re < 0 := by
    have he : E Y = 0 := ey
    have u := turn_norm neg se he
    have p : 1-(t:ℂ)^2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 ≠ t^2 by nlinarith))
    have a := Complex.normSq_pos.mpr (mul_ne_zero p ea)
    have b : 0 < 1-Complex.normSq (t:ℂ) := by
      rw [←Complex.sq_norm];nlinarith [norm_nonneg (t:ℂ)]
    exact neg_of_mul_neg_right (by linarith only [a,u] :
      (1-Complex.normSq (t:ℂ))*(G E E).re<0) b.le
  constructor
  · intro z sz vz
    let M := leval z
    have sa : M A ≠ 0 := turn_nonzero h np z sz vz
    have sm : S M = z • M := eval_shift sh _
    have my : M Y = 0 := vz
    rcases sz.eq_or_lt with sz|sz
    · right
      have w := turn_norm neg sm my
      rw [←Complex.sq_norm,sz,one_pow,sub_self,zero_mul,eq_neg_iff_add_eq_zero,zero_add] at w
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (Complex.normSq_eq_zero.mp w)).resolve_right sa)).symm
    left
    have g := turn_depend sy pos neg se sz em (show E Y=0 from ey) my
      (show S M = z • M+(0:ℂ) • E by rw [sm,zero_smul,add_zero])
    rw [sm,LinearMap.smul_apply,smul_eq_mul] at g
    exact mul_right_cancel₀ sa g
  let M := E.comp (derivative (R:=ℂ))
  have m : S M = (t:ℂ) • M+(1:ℂ) • E := by
    apply LinearMap.ext
    intro a
    rw [sh,one_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    simp only [M,E,LinearMap.comp_apply,leval_apply,derivative_mul,derivative_X,one_mul,
      eval_add,eval_mul,eval_X]
    exact add_comm _ _
  intro d
  have g := turn_depend sy pos neg se sn em (show E Y=0 from ey) (show M Y=0 from d) m
  rw [m,one_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at g
  exact ea (add_eq_left.mp g)

-- Passing to the minimal polynomial of the new root

lemma square_excluded {x : ℝ} (i : IsIntegral ℤ x) (b : 1 < x)
    {z : ℂ} (ez : aeval z (minpoly ℤ x) = 0) : z^2 ≠ 1 := by
  intro k
  have zq : aeval z (X^2-C 1 : ℤ[X]) = 0 := by simp [k]
  have iz : IsIntegral ℤ z := ⟨_,monic_X_pow_sub_C _ (by decide : 2 ≠ 0),zq⟩
  have eq := (minpoly.irreducible iz).dvd_symm (minpoly.irreducible i)
    (minpoly.isIntegrallyClosed_dvd iz ez)
  have r := aeval_eq_zero_of_dvd_aeval_eq_zero
    (eq.trans (minpoly.isIntegrallyClosed_dvd iz zq)) (minpoly.aeval ℤ x)
  simp only [map_sub, map_pow, aeval_X, map_one] at r
  nlinarith

lemma turn_factor {R : ℤ[X]} (rm : R.Monic) (u : IsUnit (R.coeff 0))
    {t : ℝ} (pt : 0 < t) (ht : t < 1) (rt : aeval t R.reverse = 0)
    (rd : ∀ z : ℂ, ‖z‖ ≤ 1 → eval z (R.reverse.map (algebraMap ℤ ℂ)) = 0 → z=t ∨ z^2=1)
    (ds : eval (t:ℂ) (derivative (R.reverse.map (algebraMap ℤ ℂ))) ≠ 0) :
    let x := t⁻¹
    let M := minpoly ℤ x
    IsPisot x ∧ IsUnit (M.coeff 0) ∧ ∃ D : ℤ[X], R=M*D ∧ D.Monic ∧ IsUnit (D.coeff 0) ∧
      ∀ z : ℂ, aeval z D = 0 → ‖z‖ < 1 ∨ z^2=1 := by
  intro x M
  have xt : x⁻¹=t := inv_inv _
  have b : 1 < x := one_lt_inv₀ pt |>.mpr ht
  have px : 0 < x := by linarith
  have rx : aeval x R = 0 := by
    rw [←reverse_point px.ne' R,xt,rt,zero_mul]
  have i : IsIntegral ℤ x := ⟨R,rm,rx⟩
  obtain ⟨D,hD⟩ := minpoly.isIntegrallyClosed_dvd i rx
  change R=M*D at hD
  have outside (z : ℂ) (hz : aeval z R = 0) (hn : 1 ≤ ‖z‖) : z = (x:ℂ) ∨ z^2 = 1 := by
    have zn : z ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [aeval_def,eval₂_eq_eval_map,←crev zn] at hz
    have ev := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ zn)
    rcases rd z⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn) ev with v|v
    · left
      rw [←xt,Complex.ofReal_inv] at v
      exact inv_injective v
    right
    rw [inv_pow,inv_eq_one] at v
    exact v
  rw [hD,mul_coeff_zero] at u
  refine ⟨⟨i,b,?_⟩,isUnit_of_mul_isUnit_left u,D,hD,
    (minpoly.monic i).of_mul_monic_left (hD ▸ rm),isUnit_of_mul_isUnit_right u,?_⟩
  · intro z mz ne
    by_contra! big
    have rz : aeval z R = 0 := by rw [hD,map_mul,mz,zero_mul]
    exact square_excluded i b mz ((outside z rz big).resolve_left ne)
  intro z dz
  by_cases small : ‖z‖ < 1
  · exact Or.inl small
  have rz : aeval z R = 0 := by rw [hD,map_mul,dz,mul_zero]
  right
  refine (outside z rz (not_lt.mp small)).resolve_left ?_
  intro zx
  subst z
  rw [aeval_def,eval₂_eq_eval_map,evalCM,Complex.ofReal_eq_zero] at dz
  have rev (p : ℤ[X]) (h : aeval x p = 0) : eval (t:ℂ) (p.reverse.map (algebraMap ℤ ℂ)) = 0 := by
    rw [evalCM,Complex.ofReal_eq_zero,←xt]
    rw [←reverse_point px.ne' p] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ px.ne')
  apply ds
  rw [hD,reverse_mul_of_domain,Polynomial.map_mul,derivative_mul,eval_add,eval_mul,eval_mul,
    rev M (minpoly.aeval _ _),rev D dz,mul_zero,zero_mul,zero_add]

lemma edge_product (l : Multiset ℂ) (hl : ∀ a∈l, ‖a‖<1 ∨ a^2=1) :
    let F := (l.map fun a => X-C a).prod
    ‖eval 0 F‖ ≤ 1 ∧ (‖eval 0 F‖ = 1 → F.reverse = C (eval 0 F)*F) := by
  induction l using Multiset.induction_on with
  | empty => simp [reverse]
  | @cons a l ih =>
    have ha := hl a (Multiset.mem_cons_self _ _)
    obtain ⟨ub,eq⟩ := ih (fun _ h => hl _ (Multiset.mem_cons_of_mem h))
    dsimp only
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C,zero_sub,
      norm_mul,norm_neg]
    rcases ha with j|j
    · have low := (mul_le_of_le_one_right (norm_nonneg a) ub).trans_lt j
      exact ⟨low.le,fun e => (low.ne e).elim⟩
    have na : ‖a‖ = 1 := by rcases sq_eq_one_iff.mp j with rfl|rfl <;> simp
    have rev : (X-C a).reverse = C (-a)*(X-C a) := by
      rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one,map_neg]
      have k : (C a : ℂ[X])^2 = 1 := by rw [←map_pow,j,map_one]
      linear_combination -k
    rw [na,one_mul]
    refine ⟨ub,fun e => ?_⟩
    rw [reverse_mul_of_domain,rev,eq e,map_mul]
    ring

lemma turn_cofactor {D : ℤ[X]} (md : D.Monic) (ud : IsUnit (D.coeff 0))
    (disc : ∀ z : ℂ, aeval z D = 0 → ‖z‖ < 1 ∨ z^2=1) :
    D.reverse = C (D.coeff 0)*D ∧ ∀ s : ℝ, 1 < s → aeval s D ≠ 0 := by
  let Q := D.map (algebraMap ℤ ℂ)
  have qm : Q.Monic := md.map _
  have h (a : ℂ) (ha : a ∈ Q.roots) : ‖a‖ < 1 ∨ a^2=1 := by
    apply disc
    rw [aeval_def,←eval_map]
    exact (mem_roots qm.ne_zero).mp ha
  have k := (edge_product _ h).2
  rw [←(IsAlgClosed.splits Q).eq_prod_roots_of_monic qm] at k
  have z : eval 0 Q = (algebraMap ℤ ℂ) (D.coeff 0) := by rw [←coeff_zero_eq_eval_zero];exact coeff_map _ _
  rw [z] at k
  constructor
  · apply Polynomial.map_injective (algebraMap ℤ ℂ) (by exact Int.cast_injective)
    rw [Polynomial.map_mul,Polynomial.map_C,show D.reverse.map (algebraMap ℤ ℂ) = Q.reverse from
      (by dsimp only [Q];rw [reverse,reverse,md.natDegree_map,reflect_map])]
    exact k (by rcases Int.isUnit_iff.mp ud with e|e <;> simp [e])
  intro s ps es
  have cs : aeval (s:ℂ) D = 0 := by rw [aeval_def,←eval_map,evalCM,es,Complex.ofReal_zero]
  have ns : 1 < ‖(s:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ s)]
    exact ps
  have w := (disc _ cs).resolve_left ns.not_gt
  rcases sq_eq_one_iff.mp w with e|e <;> simp [e] at ns

lemma strip_product {M D : ℤ[X]} (mm : M.Monic) (um : IsUnit (M.coeff 0))
    (ud : IsUnit (D.coeff 0)) (d : D.reverse = C (D.coeff 0)*D) :
    let R := M*D
    R.coeff 0*R.coeff 1-R.nextCoeff = M.coeff 0*M.coeff 1-M.nextCoeff ∧
    X*R+C (R.coeff 0)*R.reverse = D*(X*M+C (M.coeff 0)*M.reverse) := by
  have first (p q : ℤ[X]) :
      (p*q).coeff 1 = p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
  dsimp only
  rw [mul_coeff_zero,first,←coeff_one_reverse,reverse_mul_of_domain,first,
    coeff_zero_reverse,mm.leadingCoeff,d,coeff_C_mul,coeff_C_mul,map_mul]
  rcases Int.isUnit_iff.mp ud with u|u <;> rcases Int.isUnit_iff.mp um with v|v <;>
    rw [u,v,coeff_one_reverse] <;> constructor <;> simp <;> ring

-- The change preserves the Salem root and cannot return m = 2

lemma turn_different{θ σ ρ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0)
    (hzρ : aeval ρ lehmer = 0) (hr : σ < ρ)
    (m : (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff = 2) :
    (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 2-(minpoly ℤ θ).reverse.coeff 2-2*(minpoly ℤ θ).nextCoeff ≠ 2 := by
  obtain ⟨sl,su⟩ := trace_bounds hs hr hzρ
  have hu : σ+σ⁻¹ < 3 := by linarith
  obtain ⟨f,b,K,v,_,h0,h1,b0,bf,_,pos,_,ip,_,_,_,_,_,cm,cm3⟩ :=
    moment_bridge h e hs sl hu hz
  intro n
  have h2 : f 2 = -1 := by omega
  have h3 : f 3 = 1 := by have := cm3 m;omega
  have b1 := bf 0
  have b2 := bf 1
  norm_num [h0,h1,h2,h3] at b1 b2
  have bad := pos (v 0+v 1+v 2)
  simp only [map_add,LinearMap.add_apply,ip] at bad
  norm_num [b0,b1,b2,h0,h1,h2] at bad
  linarith

theorem change_pisot{θ σ ρ : ℝ} (h : IsPisot θ)
    (e : (minpoly ℤ θ).coeff 0 = 1 ∨ (minpoly ℤ θ).coeff 0 = -1)
    (hs : 1 < σ)
    (hz : aeval σ (X*minpoly ℤ θ+C ((minpoly ℤ θ).coeff 0)*(minpoly ℤ θ).reverse) = 0)
    (hzρ : aeval ρ lehmer = 0) (hr : σ < ρ)
    (m : (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff = 2) (b : 1839 ≤ 1000*θ) :
    ∃ x : ℝ, θ < x ∧ IsPisot x ∧ ((minpoly ℤ x).coeff 0 = 1 ∨ (minpoly ℤ x).coeff 0 = -1) ∧
      (minpoly ℤ x).coeff 0*(minpoly ℤ x).coeff 1-(minpoly ℤ x).nextCoeff ≠ 2 ∧
      aeval σ (X*minpoly ℤ x+C ((minpoly ℤ x).coeff 0)*(minpoly ℤ x).reverse) = 0 := by
  obtain ⟨sl,su⟩ := trace_bounds hs hr hzρ
  have np := not_reciprocal h e hs sl (by linarith) hz
  obtain ⟨R,rm,rc,ry,nxt,same⟩ := turn_form (minpoly.monic h.1) e m
  obtain ⟨t,pt,tu,rt⟩ := turn_root h e m b np
  have ht := tu.trans (inv_lt_one_of_one_lt₀ h.2.1)
  obtain ⟨rd,ds⟩ := turn_disk h e np pt ht (by rw [evalCM,rt,Complex.ofReal_zero])
  rw [←ry] at rt rd ds
  have ur : IsUnit (R.coeff 0) := by rw [rc];exact (Int.isUnit_iff.mpr e).neg
  obtain ⟨hi,um,D,fac,md,ud,disc⟩ := turn_factor rm ur pt ht rt rd ds
  obtain ⟨dr,de⟩ := turn_cofactor md ud disc
  obtain ⟨idx,strip⟩ := strip_product (minpoly.monic hi.1) um ud dr
  rw [fac] at nxt same
  rw [idx] at nxt
  rw [strip] at same
  have ne : (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 2-(minpoly ℤ θ).reverse.coeff 2-2*(minpoly ℤ θ).nextCoeff ≠ 2 :=
    turn_different h e hs hz hzρ hr m
  refine ⟨t⁻¹,?_,hi,Int.isUnit_iff.mp um,nxt ▸ ne,?_⟩
  · have u := one_div_lt_one_div_of_lt pt tu
    rwa [one_div,one_div,inv_inv] at u
  have y := congrArg (aeval σ) same
  rw [map_mul,map_mul,hz,mul_zero] at y
  exact (mul_eq_zero.mp y).resolve_left (de σ hs)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_salem_s_construction_with_exponent_1_from_a_unit_pisot_polyn_p_0125.main := by
  intro t1 t2 t3 t4 θ h e σ hs hz ρ hzρ
  by_contra! hr
  have finish (x : ℝ) (hx : IsPisot x) (ex : (minpoly ℤ x).coeff 0 = 1 ∨ (minpoly ℤ x).coeff 0 = -1)
      (ne : (minpoly ℤ x).coeff 0*(minpoly ℤ x).coeff 1-(minpoly ℤ x).nextCoeff ≠ 2)
      (sx : aeval σ (X*minpoly ℤ x+C ((minpoly ℤ x).coeff 0)*(minpoly ℤ x).reverse) = 0) : False := by
    have hg := pisot_gap hx ex hs sx
    rcases counterexample_bands hx ex hs sx hzρ hr with c|c|c|c|c
    · exact ne c.1
    · exact hr.not_ge (t1 x hx ex c σ hg sx ρ hzρ)
    · exact hr.not_ge (t2 x hx ex c σ hg sx ρ hzρ)
    · exact hr.not_ge (t3 x hx ex c σ hg sx ρ hzρ)
    exact hr.not_ge (t4 x hx ex c σ hg sx ρ hzρ)
  by_cases m : (minpoly ℤ θ).coeff 0*(minpoly ℤ θ).coeff 1-(minpoly ℤ θ).nextCoeff = 2
  · have low : 1839 ≤ 1000*θ := by
      rcases counterexample_bands h e hs hz hzρ hr with c|c|c|c|c <;> linarith [c.2.1]
    obtain ⟨x,_,hx,ex,ne,sx⟩ := change_pisot h e hs hz hzρ hr m low
    exact finish x hx ex ne sx
  exact finish θ h e m hz

end
end OMA.R_salem_s_construction_with_exponent_1_from_a_unit_pisot_polyn_p_0125_R1
