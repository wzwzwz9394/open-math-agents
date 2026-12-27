import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries ModularForm Function Filter Topology
open scoped MatrixGroups PowerSeries ModularForm Manifold Polynomial Polynomial.Bivariate

private lemma root_ratio {l : ℕ} [NeZero l] {f g : ℍ → ℂ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (hf : MDiff f) (hg : MDiff g)
    (hp : f ^ l = g ^ l) : ∃ n : ZMod l, ∀ z, f z = ζ ^ n.val * g z := by
  let D := fun (i : ℕ) (z : ℍ) => f z - ζ ^ i * g z
  have hD (i : ℕ) : MDiff (D i) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp hf).sub
      ((differentiableOn_const _).mul (UpperHalfPlane.mdifferentiable_iff.mp hg))
  have hz : ∏ i ∈ Finset.range l, D i = 0 := by
    funext z
    rw [Finset.prod_apply, Pi.zero_apply]
    have he : f z ^ l = g z ^ l := congrFun hp z
    by_cases hg0 : g z = 0
    · have hf0 : f z = 0 := by
        rw [hg0, zero_pow (NeZero.ne l)] at he
        exact (pow_eq_zero_iff (NeZero.ne l)).mp he
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (NeZero.pos l))
      simp [D, hf0, hg0]
    · have hr : (f z / g z) ^ l = 1 := by
        rw [div_pow, he, div_self (pow_ne_zero _ hg0)]
      obtain ⟨i, hi, hi'⟩ := hζ.eq_pow_of_pow_eq_one hr
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_eq_zero.mpr
        ((div_eq_iff hg0).mp hi'.symm))
  obtain ⟨i, hn, hi⟩ := (UpperHalfPlane.prod_eq_zero_iff
    (s := Finset.range l) (f := D) (fun i _ => hD i)).mp hz
  refine ⟨i, fun z => ?_⟩
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)]
  exact sub_eq_zero.mp (congrFun hi z)

private lemma nonzero {f : ℍ → ℂ}
    (h : ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → f z ≠ 0) : f ≠ 0 := by
  obtain ⟨C, hC, hn⟩ := h
  let z : ℍ := ⟨⟨0,C+1⟩, by change 0 < C+1; linarith⟩
  exact fun e => hn z (by change C < C+1; linarith) (congrFun e z)

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (n : ℕ), 0 < n →
  ∀ (f : ℍ → ℂ) (F : ℂ⟦X⟧),
  let J := fun z : ℍ => E₄ z ^ 3 / discriminant z
  let G := fun f : ℍ → ℂ => ∀ g : GL (Fin 2) ℚ,
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)
  let T := fun (f : ℍ → ℂ) (F : ℂ⟦X⟧) =>
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n F *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (f z)
  let N := fun f : ℍ → ℂ => ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → f z ≠ 0
  (∀ (a : Gamma0 m) z, f (a.val • z) = f z) → MDiff f → G f → N f → T (f ^ n) F →
  ∃ g : ℍ → ℂ, (∀ (a : Gamma0 m) z, g (a.val • z) = g z) ∧ MDiff g ∧
    G g ∧ N g ∧ T (g ^ n) (PowerSeries.map σ.toRingHom F) ∧
    ∀ p : ℂ[X][Y], Polynomial.aevalAeval J f p = 0 →
      Polynomial.aevalAeval J g (Polynomial.map (Polynomial.mapRingHom σ.toRingHom) p) = 0

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
  ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (u g : ℍ → ℂ),
  let J := fun z : ℍ => E₄ z ^ 3 / discriminant z
  let G := fun f : ℍ → ℂ => ∀ g : GL (Fin 2) ℚ,
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)
  MDiff u → u ≠ 0 → (∀ (a : Gamma0 m) z, (u ^ l) (a.val • z) = (u ^ l) z) →
  G (u ^ l) → MDiff g → g ≠ 0 →
  (∀ p : ℂ[X][Y], Polynomial.aevalAeval J (u ^ l) p = 0 →
    Polynomial.aevalAeval J g (Polynomial.map (Polynomial.mapRingHom σ.toRingHom) p) = 0) →
  ∀ z : ℍ, l ∣ analyticOrderNatAt (g ∘ ofComplex) (z : ℂ)

def H3 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (f : ℍ → ℂ), MDiff f → f ≠ 0 →
  (∀ z : ℍ, l ∣ analyticOrderNatAt (f ∘ ofComplex) (z : ℂ)) →
  ∃ u : ℍ → ℂ, MDiff u ∧ u ^ l = f

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro transport slope extract m hm
  obtain ⟨c, hc⟩ := slope m hm
  refine ⟨c, ?_⟩
  intro l hl h R σ x F hx
  obtain ⟨u, hu, hn, hg, hf, ht⟩ := hx
  have hp : Nat.Prime l := Fact.out
  have du : MDiff u := UpperHalfPlane.mdifferentiable_iff.mpr
    fun z hz => (hu z hz).differentiableAt.differentiableWithinAt
  by_cases zero : x = 0
  · subst x
    have fixed (a : Gamma0 m) (z : ℍ) : u (a.val • z) = u z := by
      simpa using ht a z
    obtain ⟨g, ig, dg, gg, ng, fg, _⟩ := transport m hm σ l hp.pos u F fixed du hg hn hf
    refine ⟨0, ⟨g, ?_, ng, gg, fg, ?_⟩, fun _ => rfl⟩
    · exact fun _ hz => (UpperHalfPlane.mdifferentiable_iff.mp dg).analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)
    · intro a z
      simpa using ig a z
  let ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  have hζ : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l hp.ne_zero
  have invariant (a : Gamma0 m) (z : ℍ) : (u ^ l) (a.val • z) = (u ^ l) z := by
    rw [Pi.pow_apply, ht, mul_pow]
    change (ζ ^ (x a).val) ^ l * u z ^ l = u z ^ l
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have dp : MDiff (u ^ l) :=
    UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp du).pow _)
  have gp : ∀ g : GL (Fin 2) ℚ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im →
      ‖(u ^ l) (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤
        Real.exp (C * z.im) := by
    intro g
    obtain ⟨C,hC,H⟩ := hg g
    have pos : (1 : ℝ) ≤ l := by exact_mod_cast hp.one_le
    refine ⟨l * C, by positivity, ?_⟩
    intro z hz
    rw [Pi.pow_apply, norm_pow, mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (H z ((le_mul_of_one_le_left hC pos).trans_lt hz)) _
  have np : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → (u ^ l) z ≠ 0 := by
    obtain ⟨C,hC,H⟩ := hn
    exact ⟨C,hC,fun z hz => pow_ne_zero _ (H z hz)⟩
  obtain ⟨g, ig, dg, gg, ng, fg, pg⟩ :=
    transport m hm σ 1 zero_lt_one (u ^ l) F invariant dp gp np (by rw [pow_one]; exact hf)
  have hd := hc l h σ u g du (nonzero hn) invariant gp dg (nonzero ng) pg
  obtain ⟨v, dv, ev⟩ := extract l g dg (nonzero ng) hd
  have phase (a : Gamma0 m) :
      ∃ n : ZMod l, ∀ z, v (a.val • z) = ζ ^ n.val * v z := by
    have dw : MDiff (fun z : ℍ => v (a.val • z)) := dv.comp
      (UpperHalfPlane.mdifferentiable_smul (g := (a.val : GL (Fin 2) ℝ)) (by simp))
    apply root_ratio hζ dw dv
    funext z
    change (v ^ l) (a.val • z) = (v ^ l) z
    rw [ev, ig]
  choose y hy using phase
  refine ⟨y, ⟨v, ?_, ?_, ?_, ?_, hy⟩, fun e => (zero e).elim⟩
  · exact fun _ hz => (UpperHalfPlane.mdifferentiable_iff.mp dv).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  · obtain ⟨C,hC,H⟩ := ng
    refine ⟨C,hC,fun z hz he => H z hz ?_⟩
    rw [← ev, Pi.pow_apply, he, zero_pow hp.ne_zero]
  · intro δ
    obtain ⟨C,hC,H⟩ := gg δ
    refine ⟨C,hC,fun z hz => ?_⟩
    let w := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) δ • z
    have bound : ‖v w‖ ^ l ≤ Real.exp (C * z.im) := by
      rw [← norm_pow, show v w ^ l = g w from congrFun ev w]
      exact H z hz
    rcases le_total ‖v w‖ 1 with small | large
    · exact small.trans (Real.one_le_exp_iff.mpr (mul_nonneg hC z.im_pos.le))
    · exact (le_self_pow₀ large hp.ne_zero).trans bound
  · rw [pow_one] at fg
    rw [← ev] at fg
    exact fg

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
