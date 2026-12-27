import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups PowerSeries Classical

/-- Negative labels distinguish the character of every conjugate. -/
private theorem relabel {X : Type} [AddCommGroup X] (R : X → ℂ⟦X⟧ → Prop)
    (nonempty : ∀ x, ∃ F, R x F)
    (mul : ∀ x y F G, R x F → R y G → R (x+y) (F*G))
    (unique : ∀ x y F, R x F → R y F → x = y)
    (σ : ℂ ≃ₐ[ℚ] ℂ)
    (conj : ∀ x F, R x F → ∃ y, R y (PowerSeries.map σ.toRingHom F) ∧ (x = 0 → y = 0)) :
    ∃ e : X →+ X, ∀ x F, R x F → R (e x) (PowerSeries.map σ.toRingHom F) := by
  classical
  choose P hp using nonempty
  choose t ht ht0 using fun x => conj x (P x) (hp x)
  have cancel (x y : X) (F : ℂ⟦X⟧) (hx : R x F)
      (hy : R y (PowerSeries.map σ.toRingHom F)) : y + t (-x) = 0 := by
    obtain ⟨a, ha, h0⟩ := conj _ _ (mul _ _ _ _ hx (hp (-x)))
    rw [map_mul] at ha
    exact (unique _ _ _ (mul _ _ _ _ hy (ht (-x))) ha).trans (h0 (add_neg_cancel x))
  have all_f (x : X) (F : ℂ⟦X⟧) (hx : R x F) :
      R (t x) (PowerSeries.map σ.toRingHom F) := by
    obtain ⟨y, hy, _⟩ := conj _ _ hx
    have eq : y = t x := add_right_cancel
      ((cancel _ _ _ hx hy).trans (cancel _ _ _ (hp x) (ht x)).symm)
    exact eq ▸ hy
  have hadd (x y : X) : t (x+y) = t x + t y := by
    have h := all_f _ _ (mul _ _ _ _ (hp x) (hp y))
    rw [map_mul] at h
    exact unique _ _ _ h (mul _ _ _ _ (ht x) (ht y))
  let e : X →+ X := { toFun := t, map_zero' := ht0 0 rfl, map_add' := hadd }
  exact ⟨e, all_f⟩

set_option maxHeartbeats 650000 in
/-- Take spans of all conjugate roots, sorted by their analytic characters. -/
private theorem spans (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Finite X]
    (R : X → ℂ⟦X⟧ → Prop) :
  let E := PowerSeries.expand l (Fact.out : Nat.Prime l).ne_zero (R := ℂ)
  (∀ x, ∃ F, R x F) →
  (∀ x y F G, R x F → R y G → R (x+y) (F*G)) →
  (∀ x y F, R x F → R y F → x = y) →
  (∀ x F, R x F → ∃ f : ℕ → ℂ, f ≠ 0 ∧ E F = PowerSeries.mk f ^ l) →
  (∃ B : X → Submodule ℂ (ℕ → ℂ),
    ∀ x f, f ∈ B x ↔ f = 0 ∨ ∃ F, R x F ∧ E F = PowerSeries.mk f ^ l) →
  (∀ (σ : ℂ ≃ₐ[ℚ] ℂ) x F, R x F →
    ∃ y, R y (PowerSeries.map σ.toRingHom F) ∧ (x = 0 → y = 0)) →
  (∀ x F, R x F → ∀ y, FiniteDimensional ℂ (Submodule.span ℂ
    {f : ℕ → ℂ | ∃ σ : ℂ ≃ₐ[ℚ] ℂ, R y (PowerSeries.map σ.toRingHom F) ∧
      E (PowerSeries.map σ.toRingHom F) = PowerSeries.mk f ^ l})) →
  ∃ V : X → Submodule ℂ (ℕ → ℂ),
  (∀ x, V x ≠ ⊥ ∧ FiniteDimensional ℂ (V x)) ∧
  (∀ x y f, f ∈ V x → f ∈ V y → f ≠ 0 → x = y) ∧
  (∀ x f, f ∈ V x → f ≠ 0 → ∃ F, R x F ∧
    PowerSeries.expand l (Fact.out : Nat.Prime l).ne_zero F = PowerSeries.mk f ^ l) ∧
  (∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ e : X →+ X, (∀ x f, f ∈ V x ↔ σ ∘ f ∈ V (e x)) ∧
    ∀ x F, R x F → R (e x) (PowerSeries.map σ.toRingHom F)) := by
  classical
  intro E nonempty mul unique root hB conj bound
  obtain ⟨B, hB⟩ := hB
  choose F hF using nonempty
  let S (y x : X) := {f : ℕ → ℂ | ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
    R y (PowerSeries.map σ.toRingHom (F x)) ∧
    E (PowerSeries.map σ.toRingHom (F x)) = PowerSeries.mk f ^ l}
  let V (y : X) := Submodule.span ℂ (⋃ x, S y x)
  have spaces (y : X) : V y ≠ ⊥ ∧ FiniteDimensional ℂ (V y) := by
    constructor
    · obtain ⟨f, hn, hp⟩ := root y (F y) (hF y)
      let idC : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.refl
      have h : PowerSeries.map idC.toRingHom (F y) = F y := by
        apply PowerSeries.ext
        intro n
        rw [PowerSeries.coeff_map]
        rfl
      have member : f ∈ V y := by
        apply Submodule.subset_span
        refine Set.mem_iUnion.mpr ⟨y, idC, ?_, ?_⟩
        · rw [h]
          exact hF y
        · rw [h, hp]
      intro eq
      rw [eq, Submodule.mem_bot] at member
      exact hn member
    · haveI (x : X) : FiniteDimensional ℂ (Submodule.span ℂ (S y x)) := bound x _ (hF x) y
      unfold V
      rw [Submodule.span_iUnion]
      infer_instance
  have rep (x : X) (f : ℕ → ℂ) (hf : f ∈ V x) (hn : f ≠ 0) :
      ∃ P, R x P ∧ E P = PowerSeries.mk f ^ l := by
    have sub : V x ≤ B x := by
      apply Submodule.span_le.mpr
      intro g hg
      obtain ⟨y, σ, hr, he⟩ := Set.mem_iUnion.mp hg
      exact (hB x g).mpr (.inr ⟨_, hr, he⟩)
    exact ((hB x f).mp (sub hf)).resolve_left hn
  have sep (x y : X) (f : ℕ → ℂ) (hx : f ∈ V x) (hy : f ∈ V y) (hn : f ≠ 0) :
      x = y := by
    obtain ⟨P, hP, pe⟩ := rep x f hx hn
    obtain ⟨Q, hQ, qe⟩ := rep y f hy hn
    have eq : P = Q := by
      apply PowerSeries.ext
      intro n
      simpa only [E, PowerSeries.coeff_expand_mul] using
        congrArg (PowerSeries.coeff (R := ℂ) (l*n)) (pe.trans qe.symm)
    exact unique _ _ _ hP (eq.symm ▸ hQ)
  choose t ht using fun σ => relabel R (fun x => ⟨F x, hF x⟩) mul unique σ (conj σ)
  have forward (σ : ℂ ≃ₐ[ℚ] ℂ) (y : X) (f : ℕ → ℂ) (hf : f ∈ V y) :
      σ ∘ f ∈ V (t σ y) := by
    change f ∈ Submodule.span ℂ (⋃ x, S y x) at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, τ, hτ, hp⟩ := Set.mem_iUnion.mp hg
      have comp : PowerSeries.map σ.toRingHom (PowerSeries.map τ.toRingHom (F x)) =
          PowerSeries.map (τ.trans σ).toRingHom (F x) := by
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_map] <;> rfl
      have hm : PowerSeries.map σ.toRingHom (PowerSeries.mk g) =
          PowerSeries.mk (σ ∘ g) := by
        apply PowerSeries.ext
        intro n
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk] <;> rfl
      refine Submodule.subset_span <| Set.mem_iUnion.mpr ⟨x, τ.trans σ, ?_, ?_⟩
      · rw [← comp]
        exact ht σ _ _ hτ
      · have h := congrArg (PowerSeries.map σ.toRingHom) hp
        simpa only [E, PowerSeries.map_expand, map_pow, hm, comp] using h
    | zero =>
      rw [show σ ∘ (0 : ℕ → ℂ) = 0 by funext n; exact map_zero σ]
      exact (V _).zero_mem
    | add f g _ _ hf hg =>
      rw [show σ ∘ (f+g) = σ ∘ f + σ ∘ g by funext n; exact map_add σ (f n) (g n)]
      exact (V _).add_mem hf hg
    | smul a f _ hf =>
      rw [show σ ∘ (a • f) = σ a • (σ ∘ f) by funext n; exact map_mul σ a (f n)]
      exact (V _).smul_mem _ hf
  refine ⟨V, spaces, sep, rep, fun σ => ⟨t σ, fun x f => ⟨forward σ x f, ?_⟩, ht σ⟩⟩
  intro hf
  have back (w : ℕ → ℂ) : σ.symm ∘ (σ ∘ w) = w := by funext n; simp
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (spaces x).1
  have h := forward σ.symm _ _ (forward σ x w hw)
  have u := forward σ.symm _ _ hf
  rw [back] at h u
  have eq := sep _ _ _ h hw hw0
  rw [eq] at u
  exact u

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
  ∃ (X : AddSubgroup (Gamma0 m → ZMod l)) (_ : Finite X),
  (∀ x, x ∈ X ↔ ∃ a : Gamma0 m → ℤ, (∀ g h, a (g*h) = a g + a h) ∧
    ∀ g, x g = (a g : ZMod l)) ∧
  (∀ x, x ∈ X ↔ ∀ g h, x (g*h) = x g + x h)

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (l : ℕ) [Fact l.Prime],
  let R := fun (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n F *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x a).val * u z
  let E := PowerSeries.expand l (Fact.out : Nat.Prime l).ne_zero (R := ℂ)
  (∀ x F, R x F → ∀ g h, x (g*h) = x g + x h) ∧
  (∀ x y F G, R x F → R y G → R (x+y) (F*G)) ∧
  (∀ x y F, R x F → R y F → x = y) ∧
  (∀ x F, R x F → ∃ f : ℕ → ℂ, f ≠ 0 ∧ E F = PowerSeries.mk f ^ l) ∧
  ∃ B : (Gamma0 m → ZMod l) → Submodule ℂ (ℕ → ℂ),
    ∀ x f, f ∈ B x ↔ f = 0 ∨ ∃ F, R x F ∧ E F = PowerSeries.mk f ^ l

def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
  let R := fun (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n F *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x a).val * u z
  ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) x F, R x F →
    ∃ y, R y (PowerSeries.map σ.toRingHom F) ∧ (x = 0 → y = 0)

def H4 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (l : ℕ) [Fact l.Prime],
  let R := fun (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) => ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      HasSum (fun n => PowerSeries.coeff n F *
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (u z ^ l)) ∧
    ∀ (a : Gamma0 m) z, u ((a : SL(2, ℤ)) • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x a).val * u z
  let E := PowerSeries.expand l (Fact.out : Nat.Prime l).ne_zero (R := ℂ)
  ∀ x F, R x F → ∀ y, FiniteDimensional ℂ (Submodule.span ℂ
    {f : ℕ → ℂ | ∃ σ : ℂ ≃ₐ[ℚ] ℂ, R y (PowerSeries.map σ.toRingHom F) ∧
      E (PowerSeries.map σ.toRingHom F) = PowerSeries.mk f ^ l})

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro chars roots transport bound m hm
  obtain ⟨c, hc⟩ := chars m hm
  obtain ⟨d, hd⟩ := transport m hm
  refine ⟨max c d, ?_⟩
  intro l hl h
  obtain ⟨X, fin, lift, add⟩ := hc l ((le_max_left _ _).trans_lt h)
  obtain ⟨hadd, mul, unique, root, B, hb⟩ := roots m hm l
  refine ⟨X, fin, lift, ?_⟩
  intro available
  refine spans l X _ available (fun x y F G => mul x.val y.val F G)
    (fun x y F hF hG => Subtype.ext (unique _ _ _ hF hG))
    (fun x F => root x.val F) ⟨fun x => B x.val, fun x => hb x.val⟩ ?_ ?_
  · intro σ x F hF
    obtain ⟨y, hy, h0⟩ := hd l ((le_max_right _ _).trans_lt h) σ x.val F hF
    refine ⟨⟨y, (add _).mpr (hadd _ _ hy)⟩, hy, ?_⟩
    intro hx
    exact Subtype.ext (h0 (congrArg Subtype.val hx))
  · exact fun x F hF y => bound m hm l x.val F hF y.val

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
