import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

/-!
# Explicit-Generator and 2-Descent Reduction for `ranksunbounded30`

Reduces `Module.finrank ℤ ranksunbounded30.Point = 30` to three classical arithmetic components:
- `H1`: existence of `30` `ℤ`-linearly independent rational points on `ranksunbounded30`
  (lower bound `30 ≤ finrank`);
- `H2`: Mordell–Weil finite generation (`Module.Finite ℤ ranksunbounded30.Point`);
- `H3`: the 2-descent weak Mordell–Weil quotient bound
  `Nat.card (ranksunbounded30.Point ⧸ (2 : ℤ) • ⊤) ≤ 2 ^ 30` (note `ranksunbounded30` has trivial
  rational 2-torsion since `4 x³ + x² + 4 a₄ x + 4 a₆` has no roots modulo `23`).

In `main`, proves unconditionally for every finitely generated `ℤ`-module `A` that
`2 ^ (Module.finrank ℤ A) ≤ Nat.card (A ⧸ (2 : ℤ) • ⊤)` by factoring the canonical surjection
`A → A ⧸ torsion ℤ A ≃ (Fin r → ℤ) → (Fin r → ZMod 2)` through `A ⧸ (2 : ℤ) • ⊤`, yielding
`finrank ≤ 30`, while `H1` and `H2` yield `30 ≤ finrank`.
-/

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R2

open EllipticCurveRank.WeierstrassCurve
open scoped Pointwise

private lemma two_pow_finrank_le_card_quot_two
    (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    2 ^ Module.finrank ℤ A ≤
      Nat.card (A ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ A))) := by
  classical
  set T : Submodule ℤ A := Submodule.torsion ℤ A
  set Q := A ⧸ T
  have hfinQ : Module.Finite ℤ Q := Module.Finite.quotient ℤ T
  have htfQ : Module.IsTorsionFree ℤ Q := inferInstance
  have hfreeQ : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  have hrank_eq : Module.finrank ℤ Q = Module.finrank ℤ A := by
    have hrank_card : Module.rank ℤ Q = Module.rank ℤ A := by
      have h1 := Submodule.rank_quotient_add_rank T
      have hT0 : Module.rank ℤ T = 0 := by
        apply le_antisymm _ zero_le
        rw [Module.rank_def]
        refine ciSup_le fun s => ?_
        have hemp : (s.1 : Set T) = ∅ := by
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hx
          obtain ⟨c, hc⟩ := x.2
          have h0 : Finsupp.single (⟨x, hx⟩ : s.1) (c : ℤ) = 0 := by
            apply linearIndependent_iff.mp s.2
            simp only [Finsupp.linearCombination_single]
            exact Subtype.ext hc
          have hne := Finsupp.single_eq_zero.mp h0
          exact nonZeroDivisors.ne_zero c.2 hne
        rw [hemp]
        simp
      simpa [hT0] using h1
    simp [Module.finrank, hrank_card]
  let b := Module.finBasis ℤ Q
  set r : ℕ := Module.finrank ℤ A
  let b' : Module.Basis (Fin r) ℤ Q := b.reindex (finCongr hrank_eq)
  let projMod2 : (Fin r → ℤ) →+ (Fin r → ZMod 2) :=
    { toFun := fun f i => (f i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun f g => by ext i; simp }
  let φ : A →+ (Fin r → ZMod 2) :=
    projMod2.comp (b'.equivFun.toAddEquiv.toAddMonoidHom.comp T.mkQ.toAddMonoidHom)
  have hφ_surj : Function.Surjective φ := by
    intro v
    let u : Fin r → ℤ := fun i => (v i).val
    obtain ⟨a, ha⟩ := T.mkQ_surjective (b'.equivFun.symm u)
    refine ⟨a, ?_⟩
    ext i
    change ((b'.equivFun (T.mkQ a) i : ℤ) : ZMod 2) = v i
    rw [ha, LinearEquiv.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  have hφ_ker : ((2 : ℤ) • (⊤ : Submodule ℤ A)).toAddSubgroup ≤ φ.ker := by
    intro x hx
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists] at hx
    rcases hx with ⟨y, _, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext i
    change ((b'.equivFun (T.mkQ ((2 : ℤ) • y)) i : ℤ) : ZMod 2) = 0
    rw [map_zsmul, map_zsmul]
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  let ψ : (A ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ A))) →+ (Fin r → ZMod 2) :=
    QuotientAddGroup.lift ((2 : ℤ) • (⊤ : Submodule ℤ A)).toAddSubgroup φ hφ_ker
  have hψ_surj : Function.Surjective ψ := by
    intro v
    obtain ⟨a, rfl⟩ := hφ_surj v
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  have hfinQuot : Finite (A ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ A))) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
    let f : (s → ZMod 2) → (A ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ A))) := fun c =>
      QuotientAddGroup.mk (∑ x : s, ((c x).val : ℤ) • (x : A))
    have hf_surj : Function.Surjective f := by
      intro q
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      have ha : a ∈ Submodule.span ℤ (s : Set A) := by rw [hs]; trivial
      rw [Submodule.mem_span_finset] at ha
      rcases ha with ⟨g, _, hg⟩
      refine ⟨fun x => (g x : ZMod 2), ?_⟩
      change QuotientAddGroup.mk (∑ x : s, (((g x : ZMod 2).val : ℤ)) • (x : A)) =
        QuotientAddGroup.mk a
      rw [QuotientAddGroup.eq, ← hg, ← Finset.sum_coe_sort s (fun x => g x • x)]
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ x : s,
          (g x • (x : A) - (((g x : ZMod 2).val : ℤ)) • (x : A)) ∈
            ((2 : ℤ) • (⊤ : Submodule ℤ A)) := by
        intro x
        rw [← sub_smul]
        have hdvd : (2 : ℤ) ∣ (g x - ((g x : ZMod 2).val : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simp)
        rcases hdvd with ⟨k, hk⟩
        rw [hk, mul_smul]
        exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
      exact Submodule.sum_mem _ (fun x _ => hterm x)
    exact Finite.of_surjective f hf_surj
  have hle : Nat.card (Fin r → ZMod 2) ≤
      Nat.card (A ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ A))) :=
    Nat.card_le_card_of_surjective ψ hψ_surj
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card] using hle

/-- Existence of `30` `ℤ`-linearly independent rational points on `ranksunbounded30`. -/
def H1 : Prop :=
  ∃ P : Fin 30 → ranksunbounded30.Point, LinearIndependent ℤ P

/-- Mordell–Weil finite generation for `ranksunbounded30`. -/
def H2 : Prop :=
  Module.Finite ℤ ranksunbounded30.Point

/-- Weak Mordell–Weil 2-descent cardinality bound on `ranksunbounded30(ℚ) / 2 ranksunbounded30(ℚ)`. -/
def H3 : Prop :=
  Nat.card (ranksunbounded30.Point ⧸ ((2 : ℤ) • (⊤ : Submodule ℤ ranksunbounded30.Point))) ≤
    2 ^ 30

theorem main : H1 → H2 → H3 →
    type_of% @EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30 := by
  intro h1 h2 h3
  have : Module.Finite ℤ ranksunbounded30.Point := h2
  obtain ⟨P, hP⟩ := h1
  have hlow : 30 ≤ Module.finrank ℤ ranksunbounded30.Point := by
    simpa using hP.fintype_card_le_finrank
  have hpow : 2 ^ Module.finrank ℤ ranksunbounded30.Point ≤ 2 ^ 30 :=
    (two_pow_finrank_le_card_quot_two ranksunbounded30.Point).trans h3
  have hhigh : Module.finrank ℤ ranksunbounded30.Point ≤ 30 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  omega

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R2
