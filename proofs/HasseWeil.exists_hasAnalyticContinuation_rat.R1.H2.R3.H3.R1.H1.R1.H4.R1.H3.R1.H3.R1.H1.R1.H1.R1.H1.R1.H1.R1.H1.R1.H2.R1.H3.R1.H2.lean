import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Divisibility of orders after coefficient conjugation

The elliptic invariant takes every complex value, and at each value we can
choose a preimage of bounded ramification. Form an orbit polynomial over
the invariant for the appropriate power of the given function. Compare
the order of each source factor with a varying scalar times a power of
the local parameter. If the requested divisibility failed, the total
order would be independent of the scalar. This property is algebraic,
hence survives arbitrary field automorphisms. Finite interpolation then
rules out the given analytic root on the conjugate side.
-/

noncomputable section
namespace A1Slopes
open Filter Topology Polynomial
open scoped Polynomial.Bivariate

variable {z : ℂ} {a b : ℂ → ℂ}

lemma analytic_eval (p : ℂ[X]) (ha : AnalyticAt ℂ a z) :
    AnalyticAt ℂ (fun t => p.eval (a t)) z := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n c ih =>
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact analyticAt_const.mul (ha.pow _)

private lemma order_sum {ι : Type} {n : ℕ∞} (hn : n ≠ ⊤)
    {f : ι → ℂ → ℂ} (s : Finset ι)
    (h : ∀ i, n < analyticOrderAt (f i) z) :
    n < analyticOrderAt (∑ i ∈ s, f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : analyticOrderAt (0 : ℂ → ℂ) z = ⊤ :=
      analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)
    rw [Finset.sum_empty, hz]
    exact lt_top_iff_ne_top.mpr hn
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (h i) ih).trans_le le_analyticOrderAt_add

theorem no_unit_root {P : ℂ → ℂ[X]} {d : ℕ} {n : ℕ∞} (hn : n ≠ ⊤)
    (hdeg : ∀ t, (P t).natDegree ≤ d)
    (hc : ∀ c : ℂ, c ≠ 0 → AnalyticAt ℂ (fun t => (P t).eval c) z ∧
      analyticOrderAt (fun t => (P t).eval c) z = n)
    (ha : AnalyticAt ℂ a z) (ha0 : a z ≠ 0)
    (hroot : ∀ᶠ t in 𝓝 z, (P t).eval (a t) = 0) : False := by
  classical
  let s := Finset.range (d + 1)
  let v := fun i : ℕ => ((i + 1 : ℕ) : ℂ)
  have hv : Function.Injective v := by
    intro i j h
    change ((i + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) at h
    exact Nat.succ.inj ((Nat.cast_inj (R := ℂ)).mp h)
  have hnz (i : ℕ) : v i ≠ 0 := by
    change ((i + 1 : ℕ) : ℂ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero i
  let L := Lagrange.basis s v
  have interp (t c : ℂ) : (P t).eval c = ∑ i ∈ s, (P t).eval (v i) * (L i).eval c := by
    have h : (P t).degree < s.card := by
      refine lt_of_le_of_lt degree_le_natDegree ?_
      rw [show s.card = d + 1 from Finset.card_range _]
      exact_mod_cast Nat.lt_succ_of_le (hdeg t)
    have e := congrArg (Polynomial.eval c) (Lagrange.eq_interpolate hv.injOn h)
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, L] using e
  let F := fun i : ℕ => fun t : ℂ => (P t).eval (v i)
  let B := fun i : ℕ => fun t : ℂ => (L i).eval (a z) - (L i).eval (a t)
  have hb (i : ℕ) : AnalyticAt ℂ (B i) z := analyticAt_const.sub (analytic_eval (L i) ha)
  have hterm (i : ℕ) : n < analyticOrderAt (F i * B i) z := by
    have hp : 0 < analyticOrderAt (B i) z := by
      apply pos_iff_ne_zero.mpr
      exact (hb i).analyticOrderAt_ne_zero.mpr (sub_self _)
    have hfi : AnalyticAt ℂ (F i) z := (hc _ (hnz i)).1
    have hoi : analyticOrderAt (F i) z = n := (hc _ (hnz i)).2
    rw [analyticOrderAt_mul hfi (hb i), hoi]
    simpa only [add_zero] using (ENat.add_lt_add_iff_left hn).mpr hp
  have he : (∑ i ∈ s, F i * B i) =ᶠ[𝓝 z] (fun t => (P t).eval (a z)) := by
    filter_upwards [hroot] with t ht
    simp only [Finset.sum_apply, Pi.mul_apply, F, B, mul_sub, Finset.sum_sub_distrib]
    rw [← interp, ← interp, ht, sub_zero]
  have hh := order_sum hn (f := fun i => F i * B i) s hterm
  rw [analyticOrderAt_congr he, (hc _ ha0).2] at hh
  exact lt_irrefl n hh

lemma unit_quotient (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z)
    (ho : analyticOrderAt a z = analyticOrderAt b z)
    (hn : analyticOrderAt b z ≠ ⊤) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ f z ≠ 0 ∧ ∀ᶠ t in 𝓝 z, a t = f t * b t := by
  obtain ⟨u, hu, hu0, hU⟩ := ha.analyticOrderAt_eq_natCast.mp
    (ho.trans (Nat.cast_analyticOrderNatAt hn).symm)
  obtain ⟨v, hv, hv0, hV⟩ := hb.analyticOrderAt_eq_natCast.mp
    (Nat.cast_analyticOrderNatAt hn).symm
  refine ⟨u / v, hu.div hv hv0, div_ne_zero hu0 hv0, ?_⟩
  filter_upwards [hU, hV, hv.continuousAt.eventually_ne hv0] with t ht hs hv'
  rw [ht, hs, Pi.div_apply, smul_eq_mul, smul_eq_mul]
  field_simp

section ScalarOrders

variable {z w : ℂ} {j g : ℂ → ℂ} {k l e d : ℕ}

-- Multiplicity depends on algebraic data. On composition one must
-- also count the order of the local parameter.
private lemma order_eval (hj : AnalyticAt ℂ j z) (p : ℂ[X]) (hp : p ≠ 0) :
    analyticOrderAt (fun t => p.eval (j t)) z =
      p.rootMultiplicity (j z) * analyticOrderAt (fun t => j t - j z) z := by
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (j z)
  have hq0 : q.eval (j z) ≠ 0 := fun h => hn (dvd_iff_isRoot.mpr h)
  let b := fun t => j t - j z
  have hb : AnalyticAt ℂ b z := hj.sub analyticAt_const
  have he : (fun t => p.eval (j t)) =
      b ^ p.rootMultiplicity (j z) * (fun t => q.eval (j t)) := by
    funext t
    conv_lhs => rw [hq]
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rfl
  rw [he, analyticOrderAt_mul (hb.pow _) (analytic_eval q hj),
    (analytic_eval q hj).analyticOrderAt_eq_zero.mpr hq0, add_zero,
    analyticOrderAt_pow hb, nsmul_eq_mul]

private def SameOrder (w : ℂ) (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ n : ℕ∞, n < ⊤ ∧ ∀ c : ℂ, c ≠ 0 →
    AnalyticAt ℂ (f c) w ∧ analyticOrderAt (f c) w = n

private lemma SameOrder.mul {f h : ℂ → ℂ → ℂ}
    (hf : SameOrder w f) (hh : SameOrder w h) :
    SameOrder w (fun c => f c * h c) := by
  obtain ⟨n, hn, hn'⟩ := hf
  obtain ⟨s, hs, hs'⟩ := hh
  refine ⟨n + s, ENat.add_lt_top.mpr ⟨hn, hs⟩, fun c hc => ?_⟩
  obtain ⟨ha, he⟩ := hn' c hc
  obtain ⟨hb, hg⟩ := hs' c hc
  exact ⟨ha.mul hb, by rw [analyticOrderAt_mul ha hb, he, hg]⟩

private lemma same_order_prod {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ → ℂ}
    (hf : ∀ i, SameOrder w (f i)) :
    SameOrder w (fun c => ∏ i ∈ s, f i c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨0, by simp, fun _ _ => ⟨analyticAt_const, ?_⟩⟩
    exact analyticOrderAt_eq_zero.mpr (.inr one_ne_zero)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

private lemma same_order_factor (hj : AnalyticAt ℂ j w)
    (he : analyticOrderAt j w = e) (hg : AnalyticAt ℂ g w)
    (hd : ¬ l ∣ k * e) :
    SameOrder w (fun c t => c * (j t) ^ k - (g t) ^ l) := by
  let n := ((k * e : ℕ) : ℕ∞)
  have hne : n ≠ analyticOrderAt (g ^ l) w := by
    intro h
    apply hd
    rw [analyticOrderAt_pow hg, nsmul_eq_mul] at h
    have ht := congrArg ENat.toNat h
    simp only [n, ENat.toNat_mul, ENat.toNat_natCast] at ht
    exact ⟨_, ht⟩
  have hn : n < ⊤ := lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _)
  refine ⟨min n (analyticOrderAt (g ^ l) w), (min_le_left _ _).trans_lt hn, fun c hc => ?_⟩
  let f := (fun _ : ℂ => c) * j ^ k
  have hconst : AnalyticAt ℂ (fun _ : ℂ => c) w := analyticAt_const
  have hf : AnalyticAt ℂ f w := hconst.mul (hj.pow k)
  have hfo : analyticOrderAt f w = n := by
    dsimp only [f]
    rw [analyticOrderAt_mul hconst (hj.pow k), hconst.analyticOrderAt_eq_zero.mpr hc,
      zero_add, analyticOrderAt_pow hj, he, nsmul_eq_mul, ← Nat.cast_mul]
  refine ⟨hf.sub (hg.pow l), ?_⟩
  change analyticOrderAt (f - g ^ l) w = _
  have hnf : analyticOrderAt f w ≠ analyticOrderAt (-(g ^ l)) w := by
    rw [hfo, analyticOrderAt_neg]
    exact hne
  rw [sub_eq_add_neg, analyticOrderAt_add_of_ne hnf, hfo, analyticOrderAt_neg]

private def slice (p : ℂ[X][Y]) (x : ℂ) (k : ℕ) (c : ℂ) : ℂ[X] :=
  p.eval (C c * (X - C x) ^ k)

private lemma slice_eval (p : ℂ[X][Y]) (x c t : ℂ) (k : ℕ) :
    (slice p x k c).eval t = p.evalEval t (c * (t - x) ^ k) := by
  unfold slice
  change evalRingHom t (p.eval _) = _
  rw [← eval₂_hom, eval₂_evalRingHom]
  simp [evalRingHom]

private lemma slice_conj (p : ℂ[X][Y]) (σ : ℂ ≃ₐ[ℚ] ℂ) (x c : ℂ) (k : ℕ) :
    slice (p.map (mapRingHom σ.toRingHom)) (σ x) k (σ c) =
      (slice p x k c).map σ.toRingHom := by
  unfold slice
  rw [← map_mapRingHom_eval_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl

-- Compare multiplicities on the source curve via the order of a local
-- parameter, then carry the integer across the field automorphism.
private lemma transfer (p : ℂ[X][Y]) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hw : AnalyticAt ℂ j w) (hz : AnalyticAt ℂ j z)
    (hwz : σ (j w) = j z)
    (he : analyticOrderAt (fun t => j t - j w) w = e) (he' : 0 < e)
    (hd : analyticOrderAt (fun t => j t - j z) z = d)
    (H : SameOrder w (fun c t => (slice p (j w) k c).eval (j t))) :
    SameOrder z (fun c t =>
      (slice (p.map (mapRingHom σ.toRingHom)) (j z) k c).eval (j t)) := by
  obtain ⟨n, hn, h⟩ := H
  let S := slice p (j w) k
  have hnz (c : ℂ) (hc : c ≠ 0) : S c ≠ 0 := by
    intro hzero
    have hh : analyticOrderAt (fun t => (S c).eval (j t)) w = n := (h _ hc).2
    apply hn.ne
    rw [← hh]
    apply analyticOrderAt_eq_top.mpr
    simp [hzero]
  have ho (c : ℂ) (hc : c ≠ 0) :
      ((S c).rootMultiplicity (j w) : ℕ∞) * (e : ℕ∞) = n := by
    rw [← he, ← order_eval hw _ (hnz c hc)]
    exact (h c hc).2
  let r := (S 1).rootMultiplicity (j w)
  refine ⟨((r * d : ℕ) : ℕ∞), lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _), ?_⟩
  intro b hb
  obtain ⟨c, rfl⟩ := σ.surjective b
  have hc : c ≠ 0 := fun h0 => hb (by rw [h0, map_zero])
  have hr : (S c).rootMultiplicity (j w) = r := by
    have hpos : (e : ℕ∞) ≠ 0 := by exact_mod_cast he'.ne'
    exact Nat.cast_inj.mp ((ENat.mul_left_strictMono hpos (ENat.natCast_ne_top e)).injective
      ((ho c hc).trans (ho 1 one_ne_zero).symm))
  rw [← hwz]
  dsimp only
  rw [slice_conj p σ (j w) c k]
  refine ⟨analytic_eval _ hz, ?_⟩
  have hn' : (S c).map σ.toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := σ.toRingHom) σ.injective).mpr (hnz _ hc)
  have ht := eq_rootMultiplicity_map (p := S c) (f := σ.toRingHom) σ.injective (j w)
  change (S c).rootMultiplicity (j w) = ((S c).map σ.toRingHom).rootMultiplicity (σ (j w)) at ht
  change analyticOrderAt (fun t => ((S c).map σ.toRingHom).eval (j t)) z = _
  rw [order_eval hz _ hn', hd, ← hwz, ← ht, hr, Nat.cast_mul]

end ScalarOrders

section LocalSlope

private lemma root_impossible {j g : ℂ → ℂ} {k d : ℕ} {z : ℂ}
    (p : ℂ[X][Y]) (hj : AnalyticAt ℂ j z) (hg : AnalyticAt ℂ g z)
    (hd : analyticOrderAt (fun t => j t - j z) z = d)
    (hk : analyticOrderAt g z = k)
    (h : SameOrder z (fun c t => (slice p (j z) k c).eval (j t)))
    (hr : ∀ t : ℂ, p.evalEval (j t) (g t ^ d) = 0) : False := by
  let b := fun t => j t - j z
  have hb : AnalyticAt ℂ b z := hj.sub analyticAt_const
  have ho : analyticOrderAt (b ^ k) z = ((k * d : ℕ) : ℕ∞) := by
    rw [analyticOrderAt_pow hb, nsmul_eq_mul, Nat.cast_mul]
    exact congrArg (fun n : ℕ∞ => (k : ℕ∞) * n) hd
  have ho' : analyticOrderAt (g ^ d) z = analyticOrderAt (b ^ k) z := by
    rw [analyticOrderAt_pow hg, nsmul_eq_mul, hk, ho, Nat.cast_mul, mul_comm]
  have hne : analyticOrderAt (b ^ k) z ≠ ⊤ := ho ▸ ENat.natCast_ne_top _
  obtain ⟨u, hu, hu0, hu'⟩ := unit_quotient (hg.pow d) (hb.pow k) ho' hne
  let P := fun t : ℂ => (p.map (evalRingHom (j t))).comp (X * C (b t ^ k))
  have hdeg (t : ℂ) : (P t).natDegree ≤ p.natDegree := by
    have h1 : (X * C (b t ^ k)).natDegree ≤ 1 :=
      (natDegree_mul_C_le _ _).trans (le_of_eq natDegree_X)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul natDegree_map_le h1).trans
      (le_of_eq (Nat.mul_one _)))
  have hp (t c : ℂ) : (P t).eval c = (slice p (j z) k c).eval (j t) := by
    dsimp only [P]
    rw [eval_comp, eval_mul, eval_X, eval_C, map_evalRingHom_eval, slice_eval]
  obtain ⟨n, hn, hc⟩ := h
  refine no_unit_root hn.ne hdeg ?_ hu hu0 ?_
  · intro c hc0
    simp only [hp]
    exact hc _ hc0
  · filter_upwards [hu'] with t ht
    change g t ^ d = u t * b t ^ k at ht
    rw [hp, slice_eval]
    change p.evalEval (j t) (u t * b t ^ k) = 0
    rw [← ht, hr]

-- Source points need not be unramified. The only bound used is that
-- the order of the chosen source parameter is less than the prime.
theorem slope {ι : Type} [Fintype ι] {j g : ℂ → ℂ} {f : ι → ℂ → ℂ}
    {l e d : ℕ} {w z : ℂ} (p : ℂ[X][Y]) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hl : l.Prime) (he' : 0 < e) (hel : e < l)
    (hw : AnalyticAt ℂ j w) (hz : AnalyticAt ℂ j z)
    (hwz : σ (j w) = j z)
    (he : analyticOrderAt (fun t => j t - j w) w = e)
    (hd : analyticOrderAt (fun t => j t - j z) z = d)
    (hf : ∀ i, AnalyticAt ℂ (f i) w) (hg : AnalyticAt ℂ g z)
    (horbit : ∀ t x : ℂ, p.evalEval (j t) x = ∏ i, (x - f i t ^ l))
    (hroot : ∀ t : ℂ, (p.map (mapRingHom σ.toRingHom)).evalEval (j t) (g t ^ d) = 0) :
    l ∣ analyticOrderNatAt g z := by
  by_cases ht : analyticOrderAt g z = ⊤
  · simp [analyticOrderNatAt, ht]
  let k := analyticOrderNatAt g z
  have hk : analyticOrderAt g z = k := (Nat.cast_analyticOrderNatAt ht).symm
  by_contra h
  have hn : ¬ l ∣ k * e := fun hke =>
    hel.not_ge (Nat.le_of_dvd he' ((hl.dvd_mul.mp hke).resolve_left h))
  let F := fun i (c t : ℂ) => c * (j t - j w) ^ k - (f i t) ^ l
  have hs (i : ι) : SameOrder w (F i) :=
    same_order_factor (hw.sub analyticAt_const) he (hf i) hn
  have ho : SameOrder w (fun c t => (slice p (j w) k c).eval (j t)) := by
    have hh := same_order_prod Finset.univ hs
    convert hh using 1
    funext c t
    rw [slice_eval, horbit, Finset.prod_apply]
  exact root_impossible _ hz hg hd hk (transfer p σ hw hz hwz he he' hd ho) hroot

end LocalSlope

end A1Slopes

namespace A1Transport

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries Filter Topology Function Set
open scoped MatrixGroups Manifold PowerSeries

variable {m : ℕ}


def Invariant (m : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : Gamma0 m, ∀ z : ℍ, f (g.val • z) = f z


private lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

private lemma delta_holo : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'


section Algebraic

open ModularForm
open scoped ModularForm

/-- The two functions used as affine coordinates. -/
def J (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

private lemma bpow {F : ℍ → ℂ} (hF : BoundedAtFilter atImInfty F) (n : ℕ) :
    BoundedAtFilter atImInfty (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const_boundedAtFilter _ (1 : ℂ)
  | succ n ih =>
    rw [pow_succ]
    exact BoundedAtFilter.mul ih hF

private lemma delta_bdd (n : ℕ) : BoundedAtFilter atImInfty (discriminant ^ n) :=
  bpow discriminant_isZeroAtImInfty.isBoundedAtImInfty n

/-- A ring of functions on the half-plane whose growth at infinity can be
cleared by multiplying by a power of the discriminant. -/
private def growth : Subring (ℍ → ℂ) where
  carrier := {F | MDiff F ∧ ∃ n : ℕ, BoundedAtFilter atImInfty (F * discriminant ^ n)}
  zero_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (0 : ℂ)
    · rw [zero_mul]
      exact const_boundedAtFilter _ (0 : ℂ)
  one_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (1 : ℂ)
    · rw [one_mul]
      exact delta_bdd 0
  add_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).add
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [show (F + G) * discriminant ^ (n+p) =
          F * discriminant ^ n * discriminant ^ p +
          G * discriminant ^ p * discriminant ^ n by rw [pow_add]; ring]
      exact BoundedAtFilter.add (BoundedAtFilter.mul hn (delta_bdd _))
        (BoundedAtFilter.mul hp (delta_bdd _))
  neg_mem' := by
    rintro F ⟨hf, n, hn⟩
    refine ⟨?_, n, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).neg
    · rw [neg_mul]
      exact BoundedAtFilter.neg hn
  mul_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [pow_add, mul_mul_mul_comm]
      exact BoundedAtFilter.mul hn hp

private def removeConstant {k : ℤ} (F E : ModularForm 𝒮ℒ k)
    (hE : (qExpansion 1 E).coeff 0 = 1) : CuspForm 𝒮ℒ k :=
  ModularForm.toCuspForm (F - (qExpansion 1 F).coeff 0 • E)
    ((ModularForm.isCuspForm_iff_coeffZero_eq_zero (F - (qExpansion 1 F).coeff 0 • E)).mp
      (ModularForm.sub_smul_isCuspForm F E hE))

set_option maxHeartbeats 1500000 in
private lemma divide_level_one {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) (n : ℕ)
    (F : ModularForm 𝒮ℒ ((n : ℤ) * 12)) :
    (fun z => F z / discriminant z ^ n) ∈ B := by
  induction n with
  | zero =>
    let G : ModularForm 𝒮ℒ 0 := ModularForm.mcast (by norm_num) F
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const G
    have he : (fun z => F z / discriminant z ^ 0) = algebraMap ℂ (ℍ → ℂ) c := by
      funext z
      rw [pow_zero, div_one]
      exact congrFun hc z
    rw [he]
    exact B.algebraMap_mem c
  | succ n ih =>
    let E : ModularForm 𝒮ℒ (((n + 1 : ℕ) : ℤ) * 12) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (n + 1)))
    have he (z : ℍ) : E z = E₄ z ^ (3 * (n + 1)) := by
      change (E₄.pow (3 * (n + 1))) z = _
      rw [ModularForm.coe_pow, Pi.pow_apply]
    have hE : (qExpansion 1 E).coeff 0 = 1 := by
      have h₄ : (qExpansion 1 E₄).coeff 0 = 1 :=
        EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
      change (qExpansion 1 (E₄.pow (3 * (n + 1)))).coeff 0 = 1
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, h₄, one_pow]
    let c := (qExpansion 1 F).coeff 0
    let G : ModularForm 𝒮ℒ ((n : ℤ) * 12) := ModularForm.mcast (by push_cast; ring)
      (CuspForm.discriminantEquiv (removeConstant F E hE))
    have hg (z : ℍ) : G z = (F z - c * E z) / discriminant z := rfl
    have eq : (fun z => F z / discriminant z ^ (n+1)) =
        (fun z => G z / discriminant z ^ n) +
          algebraMap ℂ (ℍ → ℂ) c * J ^ (n+1) := by
      funext z
      change F z / discriminant z ^ (n+1) =
        G z / discriminant z ^ n + c * J z ^ (n+1)
      rw [hg, he, J, div_pow, ← pow_mul, pow_succ (discriminant z)]
      have hd := discriminant_ne_zero z
      field_simp
      <;> ring
    rw [eq]
    exact B.add_mem (ih G) (B.mul_mem (B.algebraMap_mem c) (B.pow_mem hJ _))

open OnePoint in
private lemma full_mem {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) {F : ℍ → ℂ}
    (hF : F ∈ growth) (hi : ∀ (A : SL(2, ℤ)) z, F (A • z) = F z) : F ∈ B := by
  obtain ⟨hf,n,hn⟩ := hF
  let G := F * discriminant ^ n
  have hs (A : SL(2, ℤ)) : G ∣[(n : ℤ) * 12] A = G := by
    funext z
    rw [SL_slash_apply]
    change F (A • z) * discriminant (A • z) ^ n * denom A z ^ (-((n : ℤ) * 12)) =
      F z * discriminant z ^ n
    rw [hi, delta_move, mul_pow, _root_.zpow_neg, mul_comm (n : ℤ), _root_.zpow_mul, zpow_natCast]
    have h := denom_ne_zero A z
    field_simp
    <;> ring
  let H : ModularForm 𝒮ℒ ((n : ℤ) * 12) :=
    { toFun := G
      slash_action_eq' := by
        rintro _ ⟨A,rfl⟩
        exact hs A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
          ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro A _
        rw [hs]
        exact hn }
  have he : F = fun z => H z / discriminant z ^ n := by
    funext z
    exact (mul_div_cancel_right₀ (F z) (pow_ne_zero n (discriminant_ne_zero z))).symm
  rw [he]
  exact divide_level_one hJ n H

private lemma e_move (A : SL(2, ℤ)) (z : ℍ) :
    E₄ (A • z) = denom A z ^ (4 : ℕ) * E₄ z := by
  have hh : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  simpa only [zpow_ofNat] using hh

private lemma J_holo : MDiff J := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₄ : ℍ → ℂ) from
    E₄.holo')).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma J_move (A : SL(2, ℤ)) (z : ℍ) : J (A • z) = J z := by
  rw [J, J, e_move, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ _))]

section Ramification

open ModularForm
open scoped ModularForm

-- A quotient of two analytic functions has finitely many critical points
-- on a compact disc away from its poles. We bound all the associated
-- orders at once without computing the special values of the quotient.
private lemma chart_bound {a b : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hK' : IsConnected K) (h0 : 0 ∈ K)
    (ha : AnalyticOnNhd ℂ a K) (hb : AnalyticOnNhd ℂ b K)
    (ha0 : a 0 = 1) (hb0 : b 0 = 0) (hdb : deriv b 0 = 1) :
    ∃ N : ℕ, ∀ q ∈ K, b q ≠ 0 →
      analyticOrderNatAt (fun t => a t / b t - a q / b q) q ≤ N := by
  let G := fun q => deriv a q * b q - a q * deriv b q
  have hG : AnalyticOnNhd ℂ G K :=
    fun q hq => ((ha q hq).deriv.mul (hb q hq)).sub ((ha q hq).mul (hb q hq).deriv)
  have hG0 : G 0 ≠ 0 := by simp [G, ha0, hb0, hdb]
  have hfin := hK.finite_sdiff_of_mem_codiscreteWithin
    (hG.preimage_zero_mem_codiscreteWithin hG0 h0 hK')
  let r := a / b
  let ord := fun q : ℂ => analyticOrderNatAt (fun t => r t - r q) q
  obtain ⟨N, hN⟩ := (hfin.image ord).bddAbove
  refine ⟨max N 1, fun q hq hbq => ?_⟩
  change ord q ≤ max N 1
  by_cases hc : G q = 0
  · have ht : q ∈ K \ G ⁻¹' ({0} : Set ℂ)ᶜ := ⟨hq, by simp [hc]⟩
    exact (hN ⟨q, ht, rfl⟩).trans (le_max_left _ _)
  · have hr : AnalyticAt ℂ r q := (ha q hq).div (hb q hq) hbq
    have hdr : deriv r q ≠ 0 := by
      unfold r
      rw [deriv_div (ha q hq).differentiableAt (hb q hq).differentiableAt hbq]
      exact div_ne_zero hc (pow_ne_zero _ hbq)
    have he := hr.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hdr
    have hone : ord q = 1 := by simp [ord, analyticOrderNatAt, he]
    rw [hone]
    exact le_max_right _ _

private def qA (t : ℂ) : ℂ := UpperHalfPlane.cuspFunction 1 E₄ t ^ 3
private def qB := UpperHalfPlane.cuspFunction 1 discriminant

private lemma qA_val (z : ℍ) : qA (Periodic.qParam 1 z) = E₄ z ^ 3 := by
  unfold qA
  rw [SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero]

private lemma qB_val (z : ℍ) : qB (Periodic.qParam 1 z) = discriminant z :=
  SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant z
    one_mem_strictPeriods_SL one_ne_zero

private lemma qA_zero : qA 0 = 1 := by
  have hh : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩
  have he : UpperHalfPlane.cuspFunction 1 E₄ 0 = 1 := by simpa [qExpansion_coeff] using hh
  simp [qA, he]

private lemma qB_zero : qB 0 = 0 :=
  CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

private lemma qB_deriv : deriv qB 0 = 1 := by
  simpa [qB, qExpansion_coeff] using discriminant_qExpansion_coeff_one

private lemma qA_analytic (q : ℂ) (hq : ‖q‖ < 1) : AnalyticAt ℂ qA q := by
  have h : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 E₄) (Metric.ball 0 1) :=
    fun t ht => (ModularFormClass.differentiableAt_cuspFunction E₄
      one_pos one_mem_strictPeriods_SL (mem_ball_zero_iff.mp ht)).differentiableWithinAt
  exact (h.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq))).pow 3

private lemma qB_analytic (q : ℂ) (hq : ‖q‖ < 1) : AnalyticAt ℂ qB q := by
  have h : DifferentiableOn ℂ qB (Metric.ball 0 1) :=
    fun t ht => (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant
      one_pos one_mem_strictPeriods_SL (mem_ball_zero_iff.mp ht)).differentiableWithinAt
  exact h.analyticAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq))

private lemma q_analytic (z : ℂ) : AnalyticAt ℂ (Periodic.qParam 1) z := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have h : Periodic.qParam 1 = fun t => Complex.exp (c * t) := by
    funext t
    simp [Periodic.qParam, c]
  rw [h]
  have ha : AnalyticAt ℂ (fun t : ℂ => c * t) z := analyticAt_const.mul analyticAt_id
  exact ha.cexp'

private lemma q_deriv (z : ℂ) : deriv (Periodic.qParam 1) z ≠ 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h : Periodic.qParam 1 = fun t => Complex.exp (c * t) := by
    funext t
    simp [Periodic.qParam, c]
  rw [h, ((hasDerivAt_id' z).const_mul c).cexp.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hc one_ne_zero)

private def j : ℂ → ℂ := J ∘ ofComplex

private lemma j_analytic (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ j z :=
  (UpperHalfPlane.mdifferentiable_iff.mp J_holo).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma j_chart (z : ℂ) (hz : 0 < z.im) :
    j z = qA (Periodic.qParam 1 z) / qB (Periodic.qParam 1 z) := by
  rw [j, Function.comp_apply, ofComplex_apply_of_im_pos hz, J]
  rw [← qA_val, ← qB_val] <;> rfl

private lemma j_bound :
    ∃ N : ℕ, ∀ z : ℍ, 1 / 2 ≤ z.im →
      analyticOrderNatAt (fun t => j t - j z) (z : ℂ) ≤ N := by
  let R := Real.exp (-Real.pi)
  let K := Metric.closedBall (0 : ℂ) R
  have hR : 0 < R := Real.exp_pos _
  have hB (q : ℂ) (hq : q ∈ K) : ‖q‖ < 1 :=
    (mem_closedBall_zero_iff.mp hq).trans_lt
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
  have ha : AnalyticOnNhd ℂ qA K := fun q hq => qA_analytic q (hB q hq)
  have hb : AnalyticOnNhd ℂ qB K := fun q hq => qB_analytic q (hB q hq)
  obtain ⟨N, hN⟩ := chart_bound (isCompact_closedBall (0 : ℂ) R)
    (Metric.isConnected_closedBall hR.le) (Metric.mem_closedBall_self hR.le)
    ha hb qA_zero qB_zero qB_deriv
  refine ⟨N, fun z hz => ?_⟩
  have hq : Periodic.qParam 1 z ∈ K :=
    mem_closedBall_zero_iff.mpr (Periodic.norm_qParam_le_of_one_half_le_im hz)
  have hbn : qB (Periodic.qParam 1 z) ≠ 0 := by rw [qB_val]; exact discriminant_ne_zero z
  let F := fun t => qA t / qB t - qA (Periodic.qParam 1 z) / qB (Periodic.qParam 1 z)
  have hcomp : (fun t => j t - j z) =ᶠ[𝓝 (z : ℂ)] F ∘ Periodic.qParam 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with t ht
    rw [j_chart t ht, j_chart _ z.im_pos] <;> rfl
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hcomp,
    analyticOrderAt_comp_of_deriv_ne_zero (q_analytic _) (q_deriv _)]
  exact hN _ hq hbn

-- Omitting a finite value of J would give a nonzero modular form
-- of weight zero vanishing at infinity.
open OnePoint in
private lemma J_surj : Function.Surjective J := by
  intro c
  by_contra hc
  have hne (z : ℍ) : J z - c ≠ 0 := sub_ne_zero.mpr (fun hz => hc ⟨z, hz⟩)
  let F := fun z : ℍ => (J z - c)⁻¹
  have hh : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact ((UpperHalfPlane.mdifferentiable_iff.mp J_holo).sub (differentiableOn_const c)).inv
      (fun z _ => hne (ofComplex z))
  have hq : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have ht : Tendsto (fun z : ℍ => E₄ z ^ 3) atImInfty (𝓝 1) := by
    simpa only [Function.comp_def, qA_val, qA_zero] using
      ((qA_analytic 0 (by simp)).continuousAt.tendsto.comp hq)
  have hd : Tendsto discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have hf : Tendsto F atImInfty (𝓝 0) := by
    have he : F = fun z => discriminant z / (E₄ z ^ 3 - c * discriminant z) := by
      funext z
      have hi : J z - c = (E₄ z ^ 3 - c * discriminant z) / discriminant z := by
        rw [J, sub_div, mul_div_cancel_right₀ _ (discriminant_ne_zero _)]
      rw [show F z = (J z - c)⁻¹ from rfl, hi, inv_div]
    rw [he]
    simpa only [zero_div] using! hd.div (ht.sub (hd.const_mul c))
      (by simp : (1 : ℂ) - c * 0 ≠ 0)
  have hs (A : SL(2, ℤ)) : F ∣[(0 : ℤ)] A = F := by
    funext z
    rw [SL_slash_apply]
    simp only [F, J_move, neg_zero, zpow_zero, mul_one]
  let H : ModularForm 𝒮ℒ 0 :=
    { toFun := F
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact hs A
      holo' := hh
      bdd_at_cusps' := by
        intro a ha
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [isBoundedAt_iff_forall_SL2Z ha]
        intro A _
        rw [hs]
        exact (show IsZeroAtImInfty F from hf).isBoundedAtImInfty }
  obtain ⟨b, he⟩ := ModularFormClass.levelOne_weight_zero_const H
  change F = Function.const _ b at he
  have hfb : Tendsto F atImInfty (𝓝 b) := by rw [he]; exact tendsto_const_nhds
  have hb := tendsto_nhds_unique hfb hf
  have hfi : F UpperHalfPlane.I = 0 := (congrFun he _).trans hb
  exact inv_ne_zero (hne _) hfi

private lemma j_finite (z : ℍ) : analyticOrderAt (fun t => j t - j z) (z : ℂ) ≠ ⊤ := by
  obtain ⟨w, hw⟩ := J_surj (j z + 1)
  have ha : AnalyticOnNhd ℂ (fun t => j t - j z) {t : ℂ | 0 < t.im} :=
    fun t ht => (j_analytic t ht).sub analyticAt_const
  have hne : j w - j z ≠ 0 := by
    rw [show j w = J w by simp [j], hw]
    simp
  have ho : analyticOrderAt (fun t => j t - j z) (w : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr hne)
  exact ha.analyticOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
    (show (w : ℂ) ∈ {t : ℂ | 0 < t.im} from w.im_pos)
    (show (z : ℂ) ∈ {t : ℂ | 0 < t.im} from z.im_pos)
    (by rw [ho]; exact ENat.zero_ne_top)

theorem J_ramification :
    ∃ N : ℕ, ∀ b : ℂ, ∃ w : ℍ, J w = b ∧
      ∃ e : ℕ, 0 < e ∧ e ≤ N ∧ analyticOrderAt (fun t => j t - j w) (w : ℂ) = e := by
  obtain ⟨N, hN⟩ := j_bound
  refine ⟨N, fun b => ?_⟩
  obtain ⟨z, hz⟩ := J_surj b
  obtain ⟨A, hA⟩ := ModularGroup.exists_one_half_le_im_smul z
  let w := A • z
  let e := analyticOrderNatAt (fun t => j t - j w) (w : ℂ)
  have he : analyticOrderAt (fun t => j t - j w) (w : ℂ) = e :=
    (Nat.cast_analyticOrderNatAt (j_finite w)).symm
  refine ⟨w, (J_move A z).trans hz, e, ?_, hN w hA, he⟩
  have hn : analyticOrderAt (fun t => j t - j w) (w : ℂ) ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨(j_analytic _ w.im_pos).sub analyticAt_const, sub_self _⟩
  exact Nat.pos_of_ne_zero fun h => hn (by rw [he, h, Nat.cast_zero])

end Ramification

open scoped Classical

private abbrev Cosets (m : ℕ) := SL(2, ℤ) ⧸ Gamma0 m

private def rotate (A : SL(2, ℤ)) : (ℍ → ℂ) →+* (ℍ → ℂ) where
  toFun F z := F (A • z)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def branch (m : ℕ) (F : ℍ → ℂ) (i : Cosets m) : ℍ → ℂ :=
  rotate i.out⁻¹ F

private lemma branch_mk {F : ℍ → ℂ} (hF : Invariant m F) (A : SL(2, ℤ)) :
    branch m F (QuotientGroup.mk A) = rotate A⁻¹ F := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 m) A
  unfold branch
  rw [hg, _root_.mul_inv_rev]
  funext z
  change F ((g.val⁻¹ * A⁻¹) • z) = F (A⁻¹ • z)
  rw [mul_smul]
  exact hF g⁻¹ _

private lemma branch_eq {F : ℍ → ℂ} (hF : Invariant m F) :
    branch m F (QuotientGroup.mk 1) = F := by
  rw [branch_mk hF, inv_one]
  funext z
  change F ((1 : SL(2, ℤ)) • z) = F z
  rw [one_smul]

private lemma rotate_branch {F : ℍ → ℂ} (hF : Invariant m F)
    (A : SL(2, ℤ)) (i : Cosets m) :
    rotate A (branch m F i) = branch m F (A⁻¹ • i) := by
  induction i using QuotientGroup.induction_on with
  | _ B =>
    change rotate A (branch m F (QuotientGroup.mk B)) =
      branch m F (QuotientGroup.mk (A⁻¹ * B))
    rw [branch_mk hF, branch_mk hF, _root_.mul_inv_rev, inv_inv]
    funext z
    change F (B⁻¹ • A • z) = F ((B⁻¹ * A) • z)
    rw [mul_smul]

private lemma growth_of_exponential {F : ℍ → ℂ} (hh : MDiff F)
    (c : ℝ) (hg : ∀ z : ℍ, c < z.im → ‖F z‖ ≤ Real.exp (c * z.im)) :
    F ∈ growth := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  obtain ⟨e,he,heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : IsBoundedAtImInfty (fun z => F z * Periodic.qParam 1 z ^ n) := by
    refine isBoundedAtImInfty_iff.mpr ⟨1, c+1, fun z hz => ?_⟩
    rw [norm_mul, norm_pow, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right (hg z (by linarith)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff, show c * z.im + (n : ℝ) *
      (-2 * Real.pi * z.im) = (c - n * (2 * Real.pi)) * z.im by ring]
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hn.le.trans (le_mul_of_one_le_right (by positivity) hπ))) z.im_pos.le
  refine ⟨hh,n,?_⟩
  have h : F * discriminant ^ n =
      (fun z => F z * Periodic.qParam 1 z ^ n) * e ^ n := by
    funext z
    simp only [Pi.mul_apply, Pi.pow_apply, heq, mul_pow, mul_assoc]
  rw [h]
  exact BoundedAtFilter.mul hq (bpow (he.isBigO_one ℝ) n)

private lemma powers_grow {u : ℍ → ℂ} (l : ℕ)
    (hu : AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im})
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im))
    (A : SL(2, ℤ)) : (fun z => (u ^ l) (A • z)) ∈ growth := by
  have hh : MDiff u := UpperHalfPlane.mdifferentiable_iff.mpr hu.differentiableOn
  have hs : MDiff (fun z : ℍ => u (A • z)) :=
    hh.comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ)) (by simp))
  obtain ⟨c,_,hc⟩ := hg (mapGL ℚ A)
  rw [show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl, map_mapGL] at hc
  exact growth.pow_mem (growth_of_exponential hs c hc) l

section Orbit

open scoped Polynomial Polynomial.Bivariate Classical

private lemma bieval {A : Type} [CommRing A] [Algebra ℂ A] (x y : A) (p : ℂ[X][Y]) :
    Polynomial.aevalAeval x y p =
      (p.map (Polynomial.aeval (R := ℂ) x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C,
      Polynomial.aevalAeval_Y, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] <;> rfl

section
variable (m) [NeZero m] [Fintype (Cosets m)]

private def orbit (f : ℍ → ℂ) : Polynomial (ℍ → ℂ) :=
  ∏ i : Cosets m, (Polynomial.X + Polynomial.C (-branch m f i))

private lemma orbit_invariant {f : ℍ → ℂ} (hi : Invariant m f) (A : SL(2, ℤ)) :
    (orbit m f).map (rotate A) = orbit m f := by
  let e : Equiv.Perm (Cosets m) := MulAction.toPerm A⁻¹
  unfold orbit
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_neg,rotate_branch hi]
  <;> rfl

private lemma orbit_coeff_growth {f : ℍ → ℂ}
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) (n : ℕ) :
    (orbit m f).coeff n ∈ growth := by
  let L := Polynomial.lifts growth.subtype
  have h : orbit m f ∈ L := by
    unfold orbit
    apply L.prod_mem
    intro i _
    exact L.add_mem (Polynomial.X_mem_lifts growth.subtype)
      (Polynomial.C_mem_lifts growth.subtype ⟨_, growth.neg_mem (hg i.out⁻¹)⟩)
  obtain ⟨v,hv⟩ := (Polynomial.lifts_iff_coeff_lifts (f := growth.subtype) _).mp h n
  rw [← hv]
  exact v.property

private lemma orbit_lifts {f : ℍ → ℂ} (hi : Invariant m f)
    (hg : ∀ A : SL(2, ℤ), (fun z => f (A • z)) ∈ growth) :
    orbit m f ∈ Polynomial.lifts (Polynomial.aeval (R := ℂ) J).toRingHom := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  have hJ : J ∈ Algebra.adjoin ℂ ({J} : Set (ℍ → ℂ)) := Algebra.subset_adjoin (by simp)
  apply Algebra.adjoin_mem_exists_aeval ℂ J
  refine full_mem hJ (orbit_coeff_growth m hg n) ?_
  intro A z
  have h := congrArg (fun p : Polynomial (ℍ → ℂ) => p.coeff n) (orbit_invariant m hi A)
  change ((orbit m f).map (rotate A)).coeff n = _ at h
  rw [Polynomial.coeff_map] at h
  exact congrFun h z

private lemma orbit_root {f : ℍ → ℂ} (hi : Invariant m f) :
    (orbit m f).eval f = 0 := by
  unfold orbit
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2, ℤ)) : Cosets m))
  rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,branch_eq hi,add_neg_cancel]

private lemma at_point (x y : ℍ → ℂ) (p : ℂ[X][Y]) (z : ℍ) :
    Polynomial.aevalAeval x y p z = p.evalEval (x z) (y z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Pi.add_apply, Polynomial.evalEval_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y,
      Pi.mul_apply, Pi.pow_apply, Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_C,
      Polynomial.evalEval_X]

private lemma power_y (x y : ℍ → ℂ) (p : ℂ[X][Y]) (d : ℕ) :
    Polynomial.aevalAeval x y (p.comp (Polynomial.X ^ d)) =
      Polynomial.aevalAeval x (y ^ d) p := by
  rw [bieval, bieval, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]

private lemma orbit_eval (f : ℍ → ℂ) (p : ℂ[X][Y])
    (hp : p.map (Polynomial.aeval (R := ℂ) J).toRingHom = orbit m f)
    (z : ℍ) (x : ℂ) :
    p.evalEval (J z) x = ∏ i : Cosets m, (x - f (i.out⁻¹ • z)) := by
  have h : p.evalEval (J z) x = Polynomial.aevalAeval J (fun _ => x) p z :=
    (at_point J (fun _ => x) p z).symm
  rw [h, bieval, hp, orbit, Polynomial.eval_prod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_eq_add_neg] <;> rfl

private lemma orbit_witness {u : ℍ → ℂ} {l : ℕ}
    (hu : MDiff u) (hi : Invariant m (u ^ l))
    (hG : ∀ a : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖(u ^ l) (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) a • z)‖ ≤ Real.exp (c * z.im))
    (d : ℕ) :
    ∃ p : ℂ[X][Y], Polynomial.aevalAeval J ((u ^ l) ^ d) p = 0 ∧
      ∀ t x : ℂ, p.evalEval (j t) x =
        ∏ i : Cosets m, (x - (u (i.out⁻¹ • ofComplex t) ^ d) ^ l) := by
  have hh : MDiff (u ^ l) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp hu).pow _
  have ha : AnalyticOnNhd ℂ ((u ^ l) ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    fun _ hz => (UpperHalfPlane.mdifferentiable_iff.mp hh).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hi' : Invariant m ((u ^ l) ^ d) := by
    intro a z
    change ((u ^ l) (a.val • z)) ^ d = ((u ^ l) z) ^ d
    rw [hi]
  obtain ⟨p,hp⟩ := orbit_lifts m hi' (powers_grow d ha hG)
  change p.map (Polynomial.aeval (R := ℂ) J).toRingHom = orbit m ((u ^ l) ^ d) at hp
  refine ⟨p, by rw [bieval,hp,orbit_root m hi'], fun t x => ?_⟩
  change p.evalEval (J (ofComplex t)) x = _
  rw [orbit_eval m _ p hp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.pow_apply, ← pow_mul, Nat.mul_comm l d]

end

end Orbit
end Algebraic

end A1Transport

open A1Transport UpperHalfPlane Function
open scoped MatrixGroups Polynomial Polynomial.Bivariate Manifold

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro m hm
  haveI : NeZero m := ⟨hm.ne'⟩
  letI : Fintype (Cosets m) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ := J_ramification
  refine ⟨N, ?_⟩
  intro l hl hNl σ u g J₀ G₀ hu _ hi hG hg _ hP z
  let d := analyticOrderNatAt (fun t => j t - j z) (z : ℂ)
  have hd : analyticOrderAt (fun t => j t - j z) (z : ℂ) = d :=
    (Nat.cast_analyticOrderNatAt (j_finite z)).symm
  obtain ⟨w, hw, e, he, heN, hwe⟩ := hN (σ.symm (j z))
  have hwz : σ (j w) = j z := by
    rw [show j w = J w by simp [j], hw, σ.apply_symm_apply]
  obtain ⟨p, hp, hpoints⟩ := orbit_witness m hu hi hG d
  let f := fun (i : Cosets m) (t : ℂ) => u (i.out⁻¹ • ofComplex t) ^ d
  have hf (i : Cosets m) : AnalyticAt ℂ (f i) (w : ℂ) := by
    have hA (A : SL(2, ℤ)) : MDiff (fun t : ℍ => u (A • t)) :=
      hu.comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ)) (by simp))
    have h := hA i.out⁻¹
    exact ((UpperHalfPlane.mdifferentiable_iff.mp h).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)).pow d
  have hag : AnalyticAt ℂ (g ∘ ofComplex) (z : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hg).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  refine A1Slopes.slope p σ hl.out he (heN.trans_lt hNl)
    (j_analytic _ w.im_pos) (j_analytic _ z.im_pos) hwz hwe hd hf hag hpoints ?_
  have hconj := hP (p.comp (Polynomial.X ^ d)) (by rw [power_y]; exact hp)
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, power_y] at hconj
  intro t
  have ht := congrFun hconj (ofComplex t)
  rw [at_point, Pi.pow_apply, Pi.zero_apply] at ht
  exact ht

end
