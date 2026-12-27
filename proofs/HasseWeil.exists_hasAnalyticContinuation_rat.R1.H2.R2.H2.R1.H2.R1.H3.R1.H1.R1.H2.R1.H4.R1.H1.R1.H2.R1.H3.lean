import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Source: proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.lean
-- Reuses basic residue-relation (resRel) and Weierstrass slope identities from the sibling H1 proof.

/-!
# Finite component group for multiplicative reduction (Kodaira-Neron bound)

Proves `H3`: for a Weierstrass curve `W` over `ℚ` with multiplicative reduction at `v`
(`D.c₄ ≠ 0`, `¬ HasGoodReduction`), there is a finite list `L` of inertia-fixed points
representing every inertia-fixed point modulo good-reduction points.
-/

namespace OMA.HasseWeil_MultComp_Proof

open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum Polynomial
open scoped Classical

private abbrev Qbar := AlgebraicClosure ℚ
private noncomputable abbrev Obar := integralClosure ℤ Qbar

/- ### Section 1: Residue relation and universal Weierstrass slope identities -/

private def resRel {k : Type} [Field k] (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure k) (z : Qbar) (u : AlgebraicClosure k) : Prop :=
  ∃ a b : Obar, b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u

private lemma intCast_residueField_ne_zero (v : HeightOneSpectrum (𝓞 ℚ)) {b : ℤ}
    (hb : ¬ ((primesEquiv v).val : ℤ) ∣ b) :
    (b : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 0 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  intro h0
  apply hb
  have h1 : (b : ZMod p) = 0 := by
    have := congrArg e h0
    simpa only [map_intCast, map_zero] using this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h1

private lemma natCast_prime_residueField_eq_zero (v : HeightOneSpectrum (𝓞 ℚ)) :
    (((primesEquiv v).val : ℕ) : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  apply e.injective
  rw [map_natCast, map_zero, ZMod.natCast_self]

private lemma res_of_cres (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {z : ℚ}
    {u : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)}
    (h : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * z = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * u) :
    resRel Q ψ (algebraMap ℚ Qbar z)
      (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) u) := by
  obtain ⟨a, b, hb, hbz, hbu⟩ := h
  refine ⟨(a : Obar), (b : Obar), ?_, ?_, ?_⟩
  · intro hmem
    rw [← hψ, RingHom.mem_ker, map_intCast] at hmem
    have hbk : (b : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 := by
      apply (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).injective
      simpa only [map_intCast, map_zero] using hmem
    exact intCast_residueField_ne_zero v hb hbk
  · have h1 := congrArg (algebraMap ℚ Qbar) hbz
    simp only [map_mul, map_intCast] at h1
    have hb' : (b : Obar).val = (b : Qbar) := map_intCast (integralClosure ℤ Qbar).val b
    have ha' : (a : Obar).val = (a : Qbar) := map_intCast (integralClosure ℤ Qbar).val a
    rw [hb', ha']
    exact h1
  · have h1 := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))) hbu
    simpa only [map_mul, map_intCast] using h1

private lemma notMem_Q_iff {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) (b : Obar) :
    b ∉ Q ↔ ψ b ≠ 0 := by
  rw [← hψ, RingHom.mem_ker]

private lemma res_zero {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) :
    resRel Q ψ 0 0 :=
  ⟨0, 1, (notMem_Q_iff hψ 1).mpr (by rw [map_one]; exact one_ne_zero), by simp, by simp⟩

private lemma res_one {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) :
    resRel Q ψ 1 1 :=
  ⟨1, 1, (notMem_Q_iff hψ 1).mpr (by rw [map_one]; exact one_ne_zero), by simp, by simp⟩

private lemma res_of_obar {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) (a : Obar) :
    resRel Q ψ a.val (ψ a) :=
  ⟨a, 1, (notMem_Q_iff hψ 1).mpr (by rw [map_one]; exact one_ne_zero), by simp, by simp⟩

private lemma res_unique {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {z : Qbar} {u₁ u₂ : AlgebraicClosure k}
    (h₁ : resRel Q ψ z u₁) (h₂ : resRel Q ψ z u₂) : u₁ = u₂ := by
  obtain ⟨a₁, b₁, hb₁, hbz₁, hψ₁⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, hbz₂, hψ₂⟩ := h₂
  have heq_val : (a₁ * b₂).val = (a₂ * b₁).val := by
    change a₁.val * b₂.val = a₂.val * b₁.val
    rw [← hbz₁, ← hbz₂]
    ring
  have heq : a₁ * b₂ = a₂ * b₁ := Subtype.ext heq_val
  have hψeq := congrArg ψ heq
  rw [map_mul, map_mul, hψ₁, hψ₂] at hψeq
  have hnb₁ : ψ b₁ ≠ 0 := (notMem_Q_iff hψ b₁).mp hb₁
  have hnb₂ : ψ b₂ ≠ 0 := (notMem_Q_iff hψ b₂).mp hb₂
  have hmul : (ψ b₁ * ψ b₂) * u₁ = (ψ b₁ * ψ b₂) * u₂ := by linear_combination hψeq
  exact mul_left_cancel₀ (mul_ne_zero hnb₁ hnb₂) hmul

private lemma res_neg {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} {x : Qbar} {u : AlgebraicClosure k}
    (hx : resRel Q ψ x u) : resRel Q ψ (-x) (-u) := by
  obtain ⟨a, b, hb, hbx, hψx⟩ := hx
  refine ⟨-a, b, hb, ?_, ?_⟩
  · change b.val * (-x) = -a.val
    rw [mul_neg, hbx]
  · rw [map_neg, hψx, mul_neg]

private lemma res_add {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) :
    resRel Q ψ (x + y) (u + w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, ?_, ?_⟩
  · rw [notMem_Q_iff hψ, map_mul]
    exact mul_ne_zero ((notMem_Q_iff hψ b₁).mp hb₁) ((notMem_Q_iff hψ b₂).mp hb₂)
  · change (b₁.val * b₂.val) * (x + y) = a₁.val * b₂.val + a₂.val * b₁.val
    linear_combination b₂.val * hbx + b₁.val * hby
  · rw [map_add, map_mul, map_mul, map_mul, hψx, hψy]
    ring

private lemma res_sub {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) :
    resRel Q ψ (x - y) (u - w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact res_add hψ hx (res_neg hy)

private lemma res_mul {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) :
    resRel Q ψ (x * y) (u * w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, ?_, ?_, ?_⟩
  · rw [notMem_Q_iff hψ, map_mul]
    exact mul_ne_zero ((notMem_Q_iff hψ b₁).mp hb₁) ((notMem_Q_iff hψ b₂).mp hb₂)
  · change (b₁.val * b₂.val) * (x * y) = a₁.val * a₂.val
    rw [← hbx, ← hby]
    ring
  · rw [map_mul, map_mul, hψx, hψy]
    ring

private lemma res_pow {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x : Qbar} {u : AlgebraicClosure k} (hx : resRel Q ψ x u) (n : ℕ) :
    resRel Q ψ (x ^ n) (u ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using res_one hψ
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact res_mul hψ ih hx

private lemma res_div {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) (hw : w ≠ 0) :
    resRel Q ψ (x / y) (u / w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  have ha₂_ne : ψ a₂ ≠ 0 := by
    rw [hψy]
    exact mul_ne_zero ((notMem_Q_iff hψ b₂).mp hb₂) hw
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hby
    have ha₂0 : a₂ = 0 := Subtype.ext hby.symm
    exact ha₂_ne (by rw [ha₂0, map_zero])
  refine ⟨a₁ * b₂, b₁ * a₂, ?_, ?_, ?_⟩
  · rw [notMem_Q_iff hψ, map_mul]
    exact mul_ne_zero ((notMem_Q_iff hψ b₁).mp hb₁) ha₂_ne
  · change (b₁.val * a₂.val) * (x / y) = a₁.val * b₂.val
    rw [← hby]
    have hmul : b₁.val * (b₂.val * y) * (x / y) = (b₁.val * x) * b₂.val := by
      field_simp [hy_ne]
    rw [hmul, hbx]
  · rw [map_mul, map_mul, hψx, hψy]
    field_simp [hw]

private lemma res_natCast {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) (n : ℕ) :
    resRel Q ψ (n : Qbar) (n : AlgebraicClosure k) :=
  ⟨(n : Obar), 1, (notMem_Q_iff hψ 1).mpr (by rw [map_one]; exact one_ne_zero),
    by simp, by simp⟩

private lemma res_prime_zero (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) :
    resRel Q ψ (((primesEquiv v).val : ℕ) : Qbar) 0 := by
  have h0 : (((primesEquiv v).val : ℕ) :
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) = 0 := by
    have := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))))
      (natCast_prime_residueField_eq_zero v)
    simpa only [map_natCast, map_zero] using this
  rw [← h0]
  exact res_natCast hψ (primesEquiv v).val

private lemma slope_mul_sub_x {F : Type*} [Field F] (W' : Affine F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂)) :
    W'.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    simp
  · rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

private lemma slope_mul_sum_y {F : Type*} [Field F] (W' : Affine F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂)) :
    W'.slope x₁ x₂ y₁ y₂ * (y₁ + y₂ + W'.a₁ * x₂ + W'.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W'.a₂ * (x₁ + x₂) + W'.a₄ - W'.a₁ * y₁ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    rw [Affine.slope_of_Y_ne rfl hy]
    have hden : y₁ - W'.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hsum : y₁ + y₁ + W'.a₁ * x₁ + W'.a₃ = y₁ - W'.negY x₁ y₁ := by
      rw [Affine.negY]; ring
    rw [hsum, div_mul_cancel₀ _ hden]
    ring
  · rw [Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.equation_iff] at h₁ h₂
    field_simp [hsub]
    linear_combination h₁ - h₂

/- ### Section 2: Inertia-fixed subfield `K_ur` and Teichmuller lifts -/

private def InInertia (Q : Ideal Obar) (τ : Qbar ≃ₐ[ℚ] Qbar) : Prop :=
  ∀ x y : Obar, τ x.val = y.val → y - x ∈ Q

private def IsUnram (Q : Ideal Obar) (z : Qbar) : Prop :=
  ∀ τ : Qbar ≃ₐ[ℚ] Qbar, InInertia Q τ → τ z = z

private lemma isUnram_zero (Q : Ideal Obar) : IsUnram Q 0 := fun τ _ => map_zero τ
private lemma isUnram_one (Q : Ideal Obar) : IsUnram Q 1 := fun τ _ => map_one τ
private lemma isUnram_algebraMap (Q : Ideal Obar) (q : ℚ) : IsUnram Q (algebraMap ℚ Qbar q) :=
  fun τ _ => τ.commutes q
private lemma isUnram_natCast (Q : Ideal Obar) (n : ℕ) : IsUnram Q (n : Qbar) :=
  fun τ _ => map_natCast τ n
private lemma isUnram_neg {Q : Ideal Obar} {x : Qbar} (hx : IsUnram Q x) : IsUnram Q (-x) :=
  fun τ hτ => by rw [map_neg, hx τ hτ]
private lemma isUnram_add {Q : Ideal Obar} {x y : Qbar}
    (hx : IsUnram Q x) (hy : IsUnram Q y) : IsUnram Q (x + y) :=
  fun τ hτ => by rw [map_add, hx τ hτ, hy τ hτ]
private lemma isUnram_sub {Q : Ideal Obar} {x y : Qbar}
    (hx : IsUnram Q x) (hy : IsUnram Q y) : IsUnram Q (x - y) :=
  fun τ hτ => by rw [map_sub, hx τ hτ, hy τ hτ]
private lemma isUnram_mul {Q : Ideal Obar} {x y : Qbar}
    (hx : IsUnram Q x) (hy : IsUnram Q y) : IsUnram Q (x * y) :=
  fun τ hτ => by rw [map_mul, hx τ hτ, hy τ hτ]
private lemma isUnram_div {Q : Ideal Obar} {x y : Qbar}
    (hx : IsUnram Q x) (hy : IsUnram Q y) : IsUnram Q (x / y) :=
  fun τ hτ => by rw [map_div₀, hx τ hτ, hy τ hτ]
private lemma isUnram_pow {Q : Ideal Obar} {x : Qbar}
    (hx : IsUnram Q x) (n : ℕ) : IsUnram Q (x ^ n) :=
  fun τ hτ => by rw [map_pow, hx τ hτ]
private lemma isUnram_zpow {Q : Ideal Obar} {x : Qbar}
    (hx : IsUnram Q x) (n : ℤ) : IsUnram Q (x ^ n) :=
  fun τ hτ => by rw [map_zpow₀, hx τ hτ]

private lemma isUnram_of_fix {Q : Ideal Obar} {W : WeierstrassCurve ℚ}
    {P : (W.toAffine.baseChange Qbar).Point}
    (hfix : ∀ τ : Qbar ≃ₐ[ℚ] Qbar, InInertia Q τ →
      Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P)
    {x y : Qbar} {h : (W.toAffine.baseChange Qbar).Nonsingular x y}
    (hP : P = Affine.Point.some x y h) :
    IsUnram Q x ∧ IsUnram Q y := by
  constructor <;> intro τ hτ
  · have hm := hfix τ hτ
    rw [hP, Affine.Point.map_some] at hm
    exact (Affine.Point.some.inj hm).1
  · have hm := hfix τ hτ
    rw [hP, Affine.Point.map_some] at hm
    exact (Affine.Point.some.inj hm).2

private lemma exists_pow_eq_one_in_algClos_res (v : HeightOneSpectrum (𝓞 ℚ))
    (u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hu : u ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ u ^ ((primesEquiv v).val ^ m - 1) = 1 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let e₁ : R ≃+* ℤ_[p] := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : k ≃+* ZMod p := (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  have : Finite k := Finite.of_equiv (ZMod p) e.symm.toEquiv
  let : Fintype k := Fintype.ofFinite k
  have hk_card : Fintype.card k = p.val := by
    rw [Fintype.card_congr e.toEquiv, ZMod.card]
  let F : IntermediateField k (AlgebraicClosure k) := IntermediateField.adjoin k {u}
  have : Algebra.IsAlgebraic k (AlgebraicClosure k) := AlgebraicClosure.isAlgebraic k
  have : FiniteDimensional k F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
  have : Finite F := Module.finite_of_finite k
  let : Fintype F := Fintype.ofFinite F
  let m := Module.finrank k F
  have hm_pos : 0 < m := Module.finrank_pos
  have hcard : Fintype.card F = p.val ^ m := by
    have := Module.card_eq_pow_finrank (K := k) (V := F)
    rw [hk_card] at this
    exact this
  let uF : F := ⟨u, IntermediateField.subset_adjoin k {u} rfl⟩
  have huF : uF ≠ 0 := fun h0 => hu (congrArg Subtype.val h0)
  have hpow : uF ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one uF huF
  refine ⟨m, hm_pos, ?_⟩
  rw [← hcard]
  have := congrArg Subtype.val hpow
  simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using this

private lemma exists_unram_lift (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) :
    ∃ r : Obar, ψ r = u ∧ IsUnram Q r.val := by
  by_cases hu : u = 0
  · subst hu; exact ⟨0, map_zero ψ, isUnram_zero Q⟩
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  obtain ⟨m, hm_pos, hum⟩ := exists_pow_eq_one_in_algClos_res v u hu
  let q : ℕ := p.val ^ m - 1
  have hpm_gt : 1 < p.val ^ m := one_lt_pow₀ p.2.one_lt hm_pos.ne'
  have hq_pos : 0 < q := Nat.sub_pos_of_lt hpm_gt
  have hq_kbar_ne : (q : kbar) ≠ 0 := by
    have hp0 : (p.val : kbar) = 0 := by
      have h1 : (p.val : kbar) = algebraMap k kbar (p.val : k) := (map_natCast _ p.val).symm
      rw [h1, natCast_prime_residueField_eq_zero v, map_zero]
    have hq_eq : (q : kbar) = -1 := by
      have h1 : q + 1 = p.val ^ m := Nat.sub_add_cancel hpm_gt.le
      have h2 := congrArg (Nat.cast (R := kbar)) h1
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hp0, zero_pow hm_pos.ne'] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [hq_eq]
    exact neg_ne_zero.mpr one_ne_zero
  let P_int : ℤ[X] := X ^ q - 1
  have hP_monic : P_int.Monic := Polynomial.monic_X_pow_sub_C 1 hq_pos.ne'
  let P_Qbar : Qbar[X] := P_int.map (Int.castRingHom Qbar)
  have hP_Qbar_monic : P_Qbar.Monic := hP_monic.map _
  have hP_splits : P_Qbar.Splits := IsAlgClosed.splits P_Qbar
  have hP_prod := hP_splits.eq_prod_roots_of_monic hP_Qbar_monic
  have hroot_mem : ∀ α ∈ P_Qbar.roots, α ∈ Obar := by
    intro α hα
    rw [Polynomial.mem_roots hP_Qbar_monic.ne_zero] at hα
    refine ⟨P_int, hP_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact hα
  let rootsO : Multiset Obar := P_Qbar.roots.attach.map (fun x => ⟨x.1, hroot_mem x.1 x.2⟩)
  have hP_Obar : P_int.map (Int.castRingHom Obar) = (rootsO.map (fun r : Obar => X - C r)).prod := by
    apply Polynomial.map_injective Obar.val.toRingHom Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_multiset_prod]
    have hcomp : Obar.val.toRingHom.comp (Int.castRingHom Obar) = Int.castRingHom Qbar := by ext; simp
    rw [hcomp]
    change P_Qbar = _
    rw [hP_prod]
    simp only [rootsO, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    congr 1
    change _ = Multiset.map (fun x : {x // x ∈ P_Qbar.roots} => X - C x.1) P_Qbar.roots.attach
    conv_lhs => rw [← Multiset.attach_map_val P_Qbar.roots]
    rw [Multiset.map_map]; rfl
  let P_kbar : kbar[X] := P_int.map (Int.castRingHom kbar)
  have hP_kbar : P_kbar = (rootsO.map (fun r : Obar => X - C (ψ r))).prod := by
    have h := congrArg (Polynomial.map ψ) hP_Obar
    rw [Polynomial.map_map, Polynomial.map_multiset_prod] at h
    have hcomp : ψ.comp (Int.castRingHom Obar) = Int.castRingHom kbar := by ext; simp
    rw [hcomp] at h
    simpa only [Multiset.map_map, Function.comp_def, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] using h
  have hu_root : P_kbar.eval u = 0 := by
    have : P_kbar = X ^ q - 1 := by simp [P_kbar, P_int]
    rw [this]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    dsimp only [q]
    rw [hum, sub_self]
  rw [hP_kbar, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu_root
  obtain ⟨f, hf_mem, hf_eval⟩ := hu_root
  rw [Multiset.mem_map] at hf_mem
  obtain ⟨r, hr_mem, rfl⟩ := hf_mem
  have hψr : ψ r = u := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf_eval
    exact hf_eval.symm
  have hr_pow : r ^ q = 1 := by
    have hr_val : r.val ∈ P_Qbar.roots := by
      simp only [rootsO, Multiset.mem_map, Multiset.mem_attach, true_and, Subtype.exists] at hr_mem
      obtain ⟨a, ha, hEq⟩ := hr_mem
      have : r.val = a := congrArg Subtype.val hEq.symm
      rwa [this]
    rw [Polynomial.mem_roots hP_Qbar_monic.ne_zero] at hr_val
    have hq_val : r.val ^ q = 1 := by simpa [P_Qbar, P_int, sub_eq_zero] using hr_val
    apply Subtype.ext
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using hq_val
  refine ⟨r, hψr, ?_⟩
  intro τ hτ
  have hτr_mem : τ r.val ∈ Obar := r.2.map (τ.toAlgHom.restrictScalars ℤ)
  let r' : Obar := ⟨τ r.val, hτr_mem⟩
  have hr'_pow : r' ^ q = 1 := by
    apply Subtype.ext
    change (τ r.val) ^ q = 1
    rw [← map_pow]
    have : r.val ^ q = 1 := by
      have := congrArg Subtype.val hr_pow
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using this
    rw [this, map_one]
  have hdiff : r' - r ∈ Q := hτ r r' rfl
  have hψr' : ψ r' = u := by
    have h0 : ψ (r' - r) = 0 := RingHom.mem_ker.mp (hψ.symm ▸ hdiff)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans hψr
  by_contra hne
  have hr'_ne : r' ≠ r := fun h => hne (congrArg Subtype.val h)
  have hgeom : (r' - r) * (∑ i ∈ Finset.range q, r' ^ i * r ^ (q - 1 - i)) = r' ^ q - r ^ q := by
    have := geom_sum₂_mul r' r q
    simpa only [mul_comm (r' - r)] using this
  rw [hr'_pow, hr_pow, sub_self] at hgeom
  have hsum0 : ∑ i ∈ Finset.range q, r' ^ i * r ^ (q - 1 - i) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hr'_ne)
  have hψsum := congrArg ψ hsum0
  rw [map_zero, map_sum] at hψsum
  have hterm : ∀ i ∈ Finset.range q, ψ (r' ^ i * r ^ (q - 1 - i)) = u ^ (q - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, map_pow, hψr', hψr, ← pow_add]
    congr 1; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hψsum
  exact mul_ne_zero hq_kbar_ne (pow_ne_zero (q - 1) hu) hψsum

/- ### Section 3: Countable Galois tower extension of inertia and exact integer valuation on `K_ur` -/

private lemma isAlgebraic_rat_Qbar : Algebra.IsAlgebraic ℚ Qbar := by
  have h := AlgebraicClosure.isAlgebraic ℚ
  have halg : AlgebraicClosure.instAlgebra ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact halg ▸ h

private lemma isIntegral_rat_Qbar (x : Qbar) : _root_.IsIntegral ℚ x :=
  (isAlgebraic_rat_Qbar.isAlgebraic x).isIntegral

private lemma normal_rat_Qbar : Normal ℚ Qbar :=
  @Normal.mk ℚ Qbar _ _ _ isAlgebraic_rat_Qbar (fun _ => IsAlgClosed.splits _)

private lemma countable_Qbar : Countable Qbar := by
  have hsub : ∀ x : Qbar, ∃ f : {p : ℚ[X] // p ≠ 0},
      x ∈ (f.1.map (algebraMap ℚ Qbar)).roots.toFinset := by
    intro x
    have hi : _root_.IsIntegral ℚ x := isIntegral_rat_Qbar x
    refine ⟨⟨minpoly ℚ x, minpoly.ne_zero hi⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((minpoly.monic hi).map _).ne_zero]
    have h0 := minpoly.aeval ℚ x
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
    exact h0
  have h_inj : Function.Injective
      (fun x : Qbar => (⟨(hsub x).choose, ⟨x, (hsub x).choose_spec⟩⟩ :
        Σ f : {p : ℚ[X] // p ≠ 0}, ((f.1.map (algebraMap ℚ Qbar)).roots.toFinset : Set Qbar))) := by
    intro x y h
    exact congrArg (fun z => z.2.1) h
  have : Countable ℚ[X] := by
    refine Function.Injective.countable (f := fun p : ℚ[X] => List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)) ?_
    intro a b hab
    have hlen : a.natDegree + 1 = b.natDegree + 1 := by
      have := congrArg List.length hab
      simpa [List.length_ofFn] using this
    have hdeg : a.natDegree = b.natDegree := by omega
    ext n
    by_cases hn : n ≤ a.natDegree
    · have hna : n < (List.ofFn (fun i : Fin (a.natDegree + 1) => a.coeff i)).length := by simp; omega
      have hnb : n < (List.ofFn (fun i : Fin (b.natDegree + 1) => b.coeff i)).length := by simp; omega
      have hget := congrArg (fun l : List ℚ => l[n]?) hab
      rw [List.getElem?_eq_getElem hna, List.getElem?_eq_getElem hnb, Option.some.injEq,
        List.getElem_ofFn, List.getElem_ofFn] at hget
      exact hget
    · push Not at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have : Countable {p : ℚ[X] // p ≠ 0} := inferInstance
  have : ∀ f : {p : ℚ[X] // p ≠ 0},
      Countable ((f.1.map (algebraMap ℚ Qbar)).roots.toFinset : Set Qbar) :=
    fun _ => Finite.to_countable
  exact h_inj.countable

private lemma prime_comap_props (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (L : IntermediateField ℚ Qbar) [NumberField L] :
    let fL : 𝓞 L →+* Obar := NumberField.RingOfIntegers.mapRingHom (algebraMap L Qbar)
    let PL : Ideal (𝓞 L) := Q.comap fL
    PL.IsMaximal ∧ PL ≠ ⊥ ∧ PL.LiesOver (Ideal.span ({((primesEquiv v).val : ℤ)} : Set ℤ)) := by
  let fL : 𝓞 L →+* Obar := NumberField.RingOfIntegers.mapRingHom (algebraMap L Qbar)
  let PL : Ideal (𝓞 L) := Q.comap fL
  have hQ_prime : Q.IsPrime := hψ ▸ RingHom.ker_isPrime ψ
  have hPL_prime : PL.IsPrime := Ideal.IsPrime.comap fL
  let p : ℕ := (primesEquiv v).val
  have hp_mem : (p : 𝓞 L) ∈ PL := by
    change fL (p : 𝓞 L) ∈ Q
    rw [← hψ, RingHom.mem_ker, map_natCast, map_natCast]
    have h0 := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))))
      (natCast_prime_residueField_eq_zero v)
    simpa only [map_natCast, map_zero] using h0
  have hPL_ne_bot : PL ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact (Nat.cast_ne_zero.mpr (primesEquiv v).2.ne_zero) hp_mem
  have hPL_max : PL.IsMaximal := hPL_prime.isMaximal hPL_ne_bot
  have hPL_over : PL.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
    rw [Ideal.liesOver_iff]
    have hp_prime : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp (primesEquiv v).2).irreducible
    have hle : Ideal.span ({(p : ℤ)} : Set ℤ) ≤ PL.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [Ideal.under] using hp_mem
    exact hp_prime.eq_of_le (Ideal.IsPrime.under ℤ PL).ne_top hle
  exact ⟨hPL_max, hPL_ne_bot, hPL_over⟩

private lemma normal_subfield_maps_self {M : IntermediateField ℚ Qbar} [Normal ℚ M]
    (τ : Qbar ≃ₐ[ℚ] Qbar) (x : Qbar) (hx : x ∈ M) : τ x ∈ M := by
  have hi : _root_.IsIntegral ℚ x := isIntegral_rat_Qbar x
  have hroot : Polynomial.aeval (τ x) (minpoly ℚ x) = 0 := by
    rw [show τ x = τ.toAlgHom x from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hsplits := Normal.splits (F := ℚ) (K := M) inferInstance (⟨x, hx⟩ : M)
  have hmin_eq : minpoly ℚ (⟨x, hx⟩ : M) = minpoly ℚ x :=
    (minpoly.algHom_eq (IntermediateField.val M) Subtype.val_injective ⟨x, hx⟩).symm
  rw [hmin_eq] at hsplits
  have hprod := hsplits.eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hmap := congrArg (Polynomial.map (IntermediateField.val M : M →+* Qbar)) hprod
  rw [Polynomial.map_map] at hmap
  have hcomp : (IntermediateField.val M : M →+* Qbar).comp (algebraMap ℚ M) = algebraMap ℚ Qbar := by
    ext; simp
  rw [hcomp] at hmap
  have heval : Polynomial.eval (τ x) ((minpoly ℚ x).map (algebraMap ℚ Qbar)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hroot
    exact hroot
  rw [hmap, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.prod_eq_zero_iff, Multiset.mem_map] at heval
  obtain ⟨q, hq_mem, hq_eval⟩ := heval
  rw [Multiset.mem_map] at hq_mem
  obtain ⟨r, hr_mem, rfl⟩ := hq_mem
  rw [Multiset.mem_map] at hr_mem
  obtain ⟨s, -, rfl⟩ := hr_mem
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq_eval
  rw [hq_eval]; exact s.2

private lemma extend_inertia_step (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (L M : IntermediateField ℚ Qbar) (hLM : L ≤ M)
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (σ : L ≃ₐ[ℚ] L)
    (hσ : ∀ x y : Obar, (hx : x.1 ∈ L) → (σ ⟨x.1, hx⟩).1 = y.1 → y - x ∈ Q) :
    ∃ σ' : M ≃ₐ[ℚ] M,
      (∀ x : L, (σ' ⟨x.1, hLM x.2⟩).1 = (σ x).1) ∧
      (∀ x y : Obar, (hx : x.1 ∈ M) → (σ' ⟨x.1, hx⟩).1 = y.1 → y - x ∈ Q) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
  have : NumberField L := NumberField.mk
  have : NumberField M := NumberField.mk
  have : Normal ℚ Qbar := normal_rat_Qbar
  let : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  have : IsScalarTower ℚ L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional L M := FiniteDimensional.right ℚ L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois ℚ L M
  let : Algebra (𝓞 L) (𝓞 M) := (NumberField.RingOfIntegers.mapRingHom (algebraMap L M)).toAlgebra
  have : IsScalarTower (𝓞 L) (𝓞 M) M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (𝓞 L) L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower ℤ (𝓞 L) (𝓞 M) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  -- Lift σ to σ₀ : M ≃ₐ[ℚ] M
  let τ₀ : Qbar ≃ₐ[ℚ] Qbar := σ.liftNormal Qbar
  have hτ₀_L : ∀ x : L, τ₀ x.1 = (σ x).1 := fun x =>
    σ.liftNormal_commutes Qbar x
  let σ₀ : M ≃ₐ[ℚ] M :=
    { toFun := fun x => ⟨τ₀ x.1, normal_subfield_maps_self τ₀ x.1 x.2⟩
      invFun := fun x => ⟨τ₀.symm x.1, normal_subfield_maps_self τ₀.symm x.1 x.2⟩
      left_inv := fun x => Subtype.ext (τ₀.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (τ₀.apply_symm_apply x.1)
      map_mul' := fun a b => Subtype.ext (map_mul τ₀ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add τ₀ a.1 b.1)
      commutes' := fun r => Subtype.ext (τ₀.commutes r) }
  have hσ₀_L : ∀ x : L, (σ₀ ⟨x.1, hLM x.2⟩).1 = (σ x).1 := fun x => hτ₀_L x
  -- Primes PL in 𝓞 L and PM in 𝓞 M
  let fL : 𝓞 L →+* Obar := NumberField.RingOfIntegers.mapRingHom (algebraMap L Qbar)
  let fM : 𝓞 M →+* Obar := NumberField.RingOfIntegers.mapRingHom (algebraMap M Qbar)
  let PL : Ideal (𝓞 L) := Q.comap fL
  let PM : Ideal (𝓞 M) := Q.comap fM
  have ⟨hPL_max, hPL_ne_bot, _⟩ := prime_comap_props v Q ψ hψ L
  have ⟨hPM_max, hPM_ne_bot, _⟩ := prime_comap_props v Q ψ hψ M
  have : PL.IsMaximal := hPL_max
  have : PM.IsMaximal := hPM_max
  have hPM_over_PL : PM.LiesOver PL := by
    rw [Ideal.liesOver_iff]
    ext x; rfl
  have : PM.LiesOver PL := hPM_over_PL
  -- Action of σ₀ on 𝓞 M sends PM to a prime lying over PL
  let σ₀_O : 𝓞 M ≃+* 𝓞 M :=
    { toFun := fun x => ⟨σ₀ x.1, x.2.map (σ₀.toAlgHom.restrictScalars ℤ)⟩
      invFun := fun x => ⟨σ₀.symm x.1, x.2.map (σ₀.symm.toAlgHom.restrictScalars ℤ)⟩
      left_inv := fun x => Subtype.ext (σ₀.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ₀.apply_symm_apply x.1)
      map_mul' := fun a b => Subtype.ext (map_mul σ₀ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add σ₀ a.1 b.1) }
  let P' : Ideal (𝓞 M) := PM.comap σ₀_O.toRingHom
  have hP'_prime : P'.IsPrime := Ideal.IsPrime.comap σ₀_O.toRingHom
  have : P'.IsPrime := hP'_prime
  have hP'_over_PL : P'.LiesOver PL := by
    rw [Ideal.liesOver_iff]
    ext x
    change fL x ∈ Q ↔ fM (σ₀_O (algebraMap (𝓞 L) (𝓞 M) x)) ∈ Q
    have hval : (fM (σ₀_O (algebraMap (𝓞 L) (𝓞 M) x))).val = (σ x.1).1 := hσ₀_L x.1
    have hdiff : fM (σ₀_O (algebraMap (𝓞 L) (𝓞 M) x)) - fL x ∈ Q :=
      hσ (fL x) (fM (σ₀_O (algebraMap (𝓞 L) (𝓞 M) x))) x.1.2 hval.symm
    constructor <;> intro hx
    · have := Q.add_mem hdiff hx
      simpa using this
    · have := Q.sub_mem hx hdiff
      simpa using this
  have : P'.LiesOver PL := hP'_over_PL
  -- Step 1: Use Gal(M/L) transitivity on primes over PL to find g with g • PM = P'
  have : IsGaloisGroup (M ≃ₐ[L] M) (𝓞 L) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[L] M) (𝓞 L) (𝓞 M) L M
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup PL PM P' (M ≃ₐ[L] M)
  -- σ₁ := σ₀ ∘ g satisfies σ₁ • PM = PM
  let σ₁ : M ≃ₐ[ℚ] M := (g.restrictScalars ℚ).trans σ₀
  have hσ₁_L : ∀ x : L, (σ₁ ⟨x.1, hLM x.2⟩).1 = (σ x).1 := by
    intro x
    change (σ₀ (g (algebraMap L M x))).1 = (σ x).1
    rw [g.commutes x]
    exact hσ₀_L x
  let σ₁_O : 𝓞 M ≃+* 𝓞 M :=
    { toFun := fun x => ⟨σ₁ x.1, x.2.map (σ₁.toAlgHom.restrictScalars ℤ)⟩
      invFun := fun x => ⟨σ₁.symm x.1, x.2.map (σ₁.symm.toAlgHom.restrictScalars ℤ)⟩
      left_inv := fun x => Subtype.ext (σ₁.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ₁.apply_symm_apply x.1)
      map_mul' := fun a b => Subtype.ext (map_mul σ₁ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add σ₁ a.1 b.1) }
  have hσ₁_PM : ∀ x : 𝓞 M, σ₁_O x ∈ PM ↔ x ∈ PM := by
    intro x
    have hmem : σ₁_O x ∈ PM ↔ g • x ∈ P' := Iff.rfl
    rw [hmem, ← hg]
    exact Ideal.smul_mem_pointwise_smul_iff
  -- Step 2: σ₁ induces an (𝓞 L ⧸ PL)-automorphism of (𝓞 M ⧸ PM)
  let f_bar_ring : (𝓞 M ⧸ PM) ≃+* (𝓞 M ⧸ PM) :=
    Ideal.quotientEquiv PM PM σ₁_O (by
      apply le_antisymm
      · intro y hy
        have hpre : σ₁_O.symm y ∈ PM := (hσ₁_PM _).mp (by simpa using hy)
        have := Ideal.mem_map_of_mem (σ₁_O : 𝓞 M →+* 𝓞 M) hpre
        simpa using this
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        exact (hσ₁_PM x).mpr hx)
  have hf_bar_comm : ∀ r : 𝓞 L ⧸ PL, f_bar_ring (algebraMap (𝓞 L ⧸ PL) (𝓞 M ⧸ PM) r) =
      algebraMap (𝓞 L ⧸ PL) (𝓞 M ⧸ PM) r := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk PM (σ₁_O (algebraMap (𝓞 L) (𝓞 M) x)) =
      Ideal.Quotient.mk PM (algebraMap (𝓞 L) (𝓞 M) x)
    rw [Ideal.Quotient.eq]
    change fM (σ₁_O (algebraMap (𝓞 L) (𝓞 M) x) - algebraMap (𝓞 L) (𝓞 M) x) ∈ Q
    rw [map_sub]
    exact hσ (fL x) (fM (σ₁_O (algebraMap (𝓞 L) (𝓞 M) x))) x.1.2 (hσ₁_L x.1).symm
  let f_bar : (𝓞 M ⧸ PM) ≃ₐ[𝓞 L ⧸ PL] (𝓞 M ⧸ PM) :=
    { f_bar_ring with commutes' := hf_bar_comm }
  -- Surjectivity of stabilizerHom for Gal(M/L)
  obtain ⟨h_stab, hh_eq⟩ := Ideal.Quotient.stabilizerHom_surjective (M ≃ₐ[L] M) PL PM f_bar
  let h_gal : M ≃ₐ[L] M := h_stab.1
  let σ' : M ≃ₐ[ℚ] M := σ₁.trans (h_gal.symm.restrictScalars ℚ)
  refine ⟨σ', ?_, ?_⟩
  · intro x
    change (h_gal.symm (σ₁ ⟨x.1, hLM x.2⟩)).1 = (σ x).1
    have h1 : σ₁ ⟨x.1, hLM x.2⟩ = algebraMap L M (σ x) := Subtype.ext (hσ₁_L x)
    rw [h1, h_gal.symm.commutes (σ x)]
    rfl
  · intro x y hx hxy
    let xM : 𝓞 M := ⟨⟨x.1, hx⟩, by
      obtain ⟨p, hp, hpe⟩ := x.2
      refine ⟨p, hp, Subtype.ext ?_⟩
      change (M.val.restrictScalars ℤ) (Polynomial.aeval (⟨x.1, hx⟩ : M) p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hpe⟩
    let yM : 𝓞 M := ⟨σ' xM.1, xM.2.map (σ'.toAlgHom.restrictScalars ℤ)⟩
    have hyM_val : (fM yM).val = y.1 := hxy
    have hyM_eq : fM yM = y := Subtype.ext hyM_val
    have hxM_eq : fM xM = x := Subtype.ext rfl
    rw [← hyM_eq, ← hxM_eq, ← map_sub]
    change yM - xM ∈ PM
    rw [← Ideal.Quotient.eq]
    -- Show Ideal.Quotient.mk PM yM = Ideal.Quotient.mk PM xM, i.e., h_gal • yM ≡ σ₁_O xM ≡ h_gal • xM
    have h_act : h_gal • yM = σ₁_O xM := by
      apply Subtype.ext
      change h_gal (h_gal.symm (σ₁ xM.1)) = σ₁ xM.1
      exact h_gal.apply_symm_apply _
    have h_bar : Ideal.Quotient.stabilizerHom PM PL (M ≃ₐ[L] M) h_stab
        (Ideal.Quotient.mk PM yM) = Ideal.Quotient.mk PM (σ₁_O xM) := by
      change Ideal.Quotient.mk PM (h_gal • yM) = Ideal.Quotient.mk PM (σ₁_O xM)
      rw [h_act]
    have h_bar2 : Ideal.Quotient.stabilizerHom PM PL (M ≃ₐ[L] M) h_stab
        (Ideal.Quotient.mk PM xM) = Ideal.Quotient.mk PM (σ₁_O xM) := by
      rw [hh_eq]
      rfl
    exact (Ideal.Quotient.stabilizerHom PM PL (M ≃ₐ[L] M) h_stab).injective (h_bar.trans h_bar2.symm)

private lemma extend_inertia_to_Qbar (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (L : IntermediateField ℚ Qbar) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L)
    (hσ : ∀ x y : Obar, (hx : x.1 ∈ L) → (σ ⟨x.1, hx⟩).1 = y.1 → y - x ∈ Q) :
    ∃ τ : Qbar ≃ₐ[ℚ] Qbar, InInertia Q τ ∧ ∀ x : L, τ x.1 = (σ x).1 := by
  have : Countable Qbar := countable_Qbar
  have : Nonempty Qbar := ⟨0⟩
  have : Normal ℚ Qbar := normal_rat_Qbar
  obtain ⟨enum, henum⟩ := exists_surjective_nat Qbar
  have : Algebra.IsAlgebraic ℚ Qbar := isAlgebraic_rat_Qbar
  -- Build an increasing sequence of finite Galois fields covering Qbar together with compatible inertia automorphisms
  let StepType := Σ M : IntermediateField ℚ Qbar,
    PLift (FiniteDimensional ℚ M) × PLift (IsGalois ℚ M) × (M ≃ₐ[ℚ] M)
  let Good (s : StepType) : Prop :=
    ∀ x y : Obar, (hx : x.1 ∈ s.1) → (s.2.2.2 ⟨x.1, hx⟩).1 = y.1 → y - x ∈ Q
  let stepFn : ∀ (n : ℕ) (cur : {s : StepType // Good s}),
      {next : {s : StepType // Good s} //
        ∃ hle : cur.1.1 ≤ next.1.1, enum n ∈ next.1.1 ∧
          ∀ x : cur.1.1, (next.1.2.2.2 ⟨x.1, hle x.2⟩).1 = (cur.1.2.2.2 x).1} := fun n cur =>
    let M₀ := cur.1.1
    letI : FiniteDimensional ℚ M₀ := cur.1.2.1.down
    letI : IsGalois ℚ M₀ := cur.1.2.2.1.down
    let σ₀ := cur.1.2.2.2
    let A : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {enum n}
    haveI : FiniteDimensional ℚ A :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (enum n)).isIntegral
    have hM₀A_fd : FiniteDimensional ℚ (M₀ ⊔ A : IntermediateField ℚ Qbar) := by
      -- Both M₀ and A are finite-dim over ℚ; their join is generated by their finite bases
      let b1 := Module.finBasis ℚ M₀
      let b2 := Module.finBasis ℚ A
      let S : Set Qbar := Set.range (fun i => (b1 i).1) ∪ Set.range (fun j => (b2 j).1)
      have hS_fin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
      have hle : (M₀ ⊔ A : IntermediateField ℚ Qbar) ≤ IntermediateField.adjoin ℚ S := by
        refine sup_le ?_ ?_
        · intro x hx
          have hsum : (⟨x, hx⟩ : M₀) = ∑ i, b1.repr ⟨x, hx⟩ i • b1 i := (b1.sum_repr ⟨x, hx⟩).symm
          have hval : x = ∑ i, algebraMap ℚ Qbar (b1.repr ⟨x, hx⟩ i) * (b1 i).1 := by
            have := congrArg Subtype.val hsum
            simpa [Algebra.smul_def] using this
          rw [hval]
          refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
            ((IntermediateField.adjoin ℚ S).algebraMap_mem _)
            (IntermediateField.subset_adjoin ℚ S (Or.inl ⟨i, rfl⟩))
        · intro x hx
          have hsum : (⟨x, hx⟩ : A) = ∑ j, b2.repr ⟨x, hx⟩ j • b2 j := (b2.sum_repr ⟨x, hx⟩).symm
          have hval : x = ∑ j, algebraMap ℚ Qbar (b2.repr ⟨x, hx⟩ j) * (b2 j).1 := by
            have := congrArg Subtype.val hsum
            simpa [Algebra.smul_def] using this
          rw [hval]
          refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
            ((IntermediateField.adjoin ℚ S).algebraMap_mem _)
            (IntermediateField.subset_adjoin ℚ S (Or.inr ⟨j, rfl⟩))
      have : Set.Finite S := hS_fin
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
        IntermediateField.finiteDimensional_adjoin
          (fun z _ => isIntegral_rat_Qbar z)
      exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion hle).injective
    let B : IntermediateField ℚ Qbar := M₀ ⊔ A
    have : FiniteDimensional ℚ B := hM₀A_fd
    let M₁ : IntermediateField ℚ Qbar := IntermediateField.normalClosure ℚ B Qbar
    have : FiniteDimensional ℚ M₁ := normalClosure.is_finiteDimensional ℚ B Qbar
    have : Normal ℚ M₁ := normalClosure.normal ℚ B Qbar
    have : IsGalois ℚ M₁ := ⟨⟩
    have hM₀M₁ : M₀ ≤ M₁ := le_sup_left.trans (IntermediateField.le_normalClosure B)
    have hAB : A ≤ B := le_sup_right
    have henum_M₁ : enum n ∈ M₁ :=
      IntermediateField.le_normalClosure B (hAB (IntermediateField.subset_adjoin ℚ {enum n} rfl))
    have hEx := extend_inertia_step v Q ψ hψ M₀ M₁ hM₀M₁ σ₀ cur.2
    ⟨⟨⟨M₁, ⟨inferInstance⟩, ⟨inferInstance⟩, hEx.choose⟩, hEx.choose_spec.2⟩,
      ⟨hM₀M₁, henum_M₁, hEx.choose_spec.1⟩⟩
  let seq : ℕ → {s : StepType // Good s} :=
    Nat.rec ⟨⟨L, ⟨inferInstance⟩, ⟨inferInstance⟩, σ⟩, hσ⟩ (fun n cur => (stepFn n cur).1)
  have hstep_le : ∀ n, (seq n).1.1 ≤ (seq (n + 1)).1.1 := fun n => (stepFn n (seq n)).2.choose
  have hstep_enum : ∀ n, enum n ∈ (seq (n + 1)).1.1 := fun n => (stepFn n (seq n)).2.choose_spec.1
  have hstep_compat : ∀ n (x : (seq n).1.1),
      ((seq (n + 1)).1.2.2.2 ⟨x.1, hstep_le n x.2⟩).1 = ((seq n).1.2.2.2 x).1 :=
    fun n x => (stepFn n (seq n)).2.choose_spec.2 x
  have hmono : ∀ m n, m ≤ n → (seq m).1.1 ≤ (seq n).1.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hstep_le _)
  have hcompat : ∀ m n (hmn : m ≤ n) (x : (seq m).1.1),
      ((seq n).1.2.2.2 ⟨x.1, hmono m n hmn x.2⟩).1 = ((seq m).1.2.2.2 x).1 := by
    intro m n hmn
    induction hmn with
    | refl => intro x; rfl
    | step h ih =>
      intro x
      exact (hstep_compat _ ⟨x.1, hmono m _ h x.2⟩).trans (ih x)
  have hcompat_symm : ∀ m n (hmn : m ≤ n) (x : (seq m).1.1),
      ((seq n).1.2.2.2.symm ⟨x.1, hmono m n hmn x.2⟩).1 = ((seq m).1.2.2.2.symm x).1 := by
    intro m n hmn x
    let y := (seq m).1.2.2.2.symm x
    have hy : ((seq n).1.2.2.2 ⟨y.1, hmono m n hmn y.2⟩).1 = x.1 := by
      rw [hcompat m n hmn y]; simp [y]
    have h2 : (seq n).1.2.2.2 ⟨y.1, hmono m n hmn y.2⟩ = ⟨x.1, hmono m n hmn x.2⟩ := Subtype.ext hy
    have h3 := congrArg (fun z => ((seq n).1.2.2.2.symm z).1) h2
    simpa only [AlgEquiv.symm_apply_apply] using h3.symm
  have hcover : ∀ x : Qbar, ∃ n, x ∈ (seq n).1.1 := by
    intro x
    obtain ⟨n, rfl⟩ := henum x
    exact ⟨n + 1, hstep_enum n⟩
  let toF : Qbar → Qbar := fun x =>
    let n := (hcover x).choose
    ((seq n).1.2.2.2 ⟨x, (hcover x).choose_spec⟩).1
  let invF : Qbar → Qbar := fun x =>
    let n := (hcover x).choose
    ((seq n).1.2.2.2.symm ⟨x, (hcover x).choose_spec⟩).1
  have htoF_eq : ∀ n (x : Qbar) (hx : x ∈ (seq n).1.1), toF x = ((seq n).1.2.2.2 ⟨x, hx⟩).1 := by
    intro n x hx
    let m := (hcover x).choose
    have hm : x ∈ (seq m).1.1 := (hcover x).choose_spec
    rcases le_total m n with hmn | hnm
    · exact (hcompat m n hmn ⟨x, hm⟩).symm
    · exact hcompat n m hnm ⟨x, hx⟩
  have hinvF_eq : ∀ n (x : Qbar) (hx : x ∈ (seq n).1.1),
      invF x = ((seq n).1.2.2.2.symm ⟨x, hx⟩).1 := by
    intro n x hx
    let m := (hcover x).choose
    have hm : x ∈ (seq m).1.1 := (hcover x).choose_spec
    rcases le_total m n with hmn | hnm
    · exact (hcompat_symm m n hmn ⟨x, hm⟩).symm
    · exact hcompat_symm n m hnm ⟨x, hx⟩
  let τ : Qbar ≃ₐ[ℚ] Qbar :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        obtain ⟨n, hx⟩ := hcover x
        have h1 : toF x ∈ (seq n).1.1 := by rw [htoF_eq n x hx]; exact ((seq n).1.2.2.2 ⟨x, hx⟩).2
        rw [hinvF_eq n (toF x) h1]
        have h2 : (⟨toF x, h1⟩ : (seq n).1.1) = (seq n).1.2.2.2 ⟨x, hx⟩ :=
          Subtype.ext (htoF_eq n x hx)
        rw [h2, AlgEquiv.symm_apply_apply]
      right_inv := fun x => by
        obtain ⟨n, hx⟩ := hcover x
        have h1 : invF x ∈ (seq n).1.1 := by
          rw [hinvF_eq n x hx]; exact ((seq n).1.2.2.2.symm ⟨x, hx⟩).2
        rw [htoF_eq n (invF x) h1]
        have h2 : (⟨invF x, h1⟩ : (seq n).1.1) = (seq n).1.2.2.2.symm ⟨x, hx⟩ :=
          Subtype.ext (hinvF_eq n x hx)
        rw [h2, AlgEquiv.apply_symm_apply]
      map_mul' := fun x y => by
        obtain ⟨m, hx⟩ := hcover x
        obtain ⟨n, hy⟩ := hcover y
        let k := max m n
        have hxk : x ∈ (seq k).1.1 := hmono m k (le_max_left m n) hx
        have hyk : y ∈ (seq k).1.1 := hmono n k (le_max_right m n) hy
        rw [htoF_eq k (x * y) ((seq k).1.1.mul_mem hxk hyk), htoF_eq k x hxk, htoF_eq k y hyk]
        exact congrArg Subtype.val (map_mul (seq k).1.2.2.2 ⟨x, hxk⟩ ⟨y, hyk⟩)
      map_add' := fun x y => by
        obtain ⟨m, hx⟩ := hcover x
        obtain ⟨n, hy⟩ := hcover y
        let k := max m n
        have hxk : x ∈ (seq k).1.1 := hmono m k (le_max_left m n) hx
        have hyk : y ∈ (seq k).1.1 := hmono n k (le_max_right m n) hy
        rw [htoF_eq k (x + y) ((seq k).1.1.add_mem hxk hyk), htoF_eq k x hxk, htoF_eq k y hyk]
        exact congrArg Subtype.val (map_add (seq k).1.2.2.2 ⟨x, hxk⟩ ⟨y, hyk⟩)
      commutes' := fun r => by
        rw [htoF_eq 0 (algebraMap ℚ Qbar r) (L.algebraMap_mem r)]
        exact congrArg Subtype.val (σ.commutes r) }
  refine ⟨τ, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨n, hx⟩ := hcover x.1
    rw [show τ x.1 = ((seq n).1.2.2.2 ⟨x.1, hx⟩).1 from htoF_eq n x.1 hx] at hxy
    exact (seq n).2 x y hx hxy
  · intro x
    exact htoF_eq 0 x.1 x.2

private lemma unramified_val_int (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {z : Qbar} (hz_unram : IsUnram Q z) (hz0 : z ≠ 0) :
    ∃ m : ℤ, ∃ u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)),
      u ≠ 0 ∧ resRel Q ψ (z / (((primesEquiv v).val : ℕ) : Qbar) ^ m) u := by
  let p : Nat.Primes := primesEquiv v
  have : Normal ℚ Qbar := normal_rat_Qbar
  let L₀ : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ L₀ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_rat_Qbar z)
  let L : IntermediateField ℚ Qbar := IntermediateField.normalClosure ℚ L₀ Qbar
  have : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ L₀ Qbar
  have : Normal ℚ L := normalClosure.normal ℚ L₀ Qbar
  have : IsGalois ℚ L := ⟨⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : NumberField L := NumberField.mk
  let fL : 𝓞 L →+* Obar := NumberField.RingOfIntegers.mapRingHom (algebraMap L Qbar)
  let PL : Ideal (𝓞 L) := Q.comap fL
  let pℤ : Ideal ℤ := Ideal.span ({(p.val : ℤ)} : Set ℤ)
  have ⟨hPL_max, hPL_ne_bot, hPL_over⟩ := prime_comap_props v Q ψ hψ L
  have : PL.IsMaximal := hPL_max
  have : PL.LiesOver pℤ := hPL_over
  have : pℤ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp p.2).irreducible
  have hpℤ_ne_bot : pℤ ≠ ⊥ := by
    intro hbot
    have hmem : ((p : ℕ) : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_bot] at hmem
    exact Nat.cast_ne_zero.mpr p.2.ne_zero hmem
  -- z is fixed by every σ ∈ Ideal.inertia (L ≃ₐ[ℚ] L) PL
  let I_L : Subgroup (L ≃ₐ[ℚ] L) := PL.inertia (L ≃ₐ[ℚ] L)
  let E : IntermediateField ℚ L := FixedPoints.intermediateField I_L
  let zL : L := ⟨z, IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin ℚ {z} rfl)⟩
  have hzL_fixed : zL ∈ E := by
    intro σ
    have hσ_in : ∀ x y : Obar, (hx : x.1 ∈ L) → (σ.1 ⟨x.1, hx⟩).1 = y.1 → y - x ∈ Q := by
      intro x y hx hxy
      let xL : 𝓞 L := ⟨⟨x.1, hx⟩, by
        obtain ⟨q, hq, hqe⟩ := x.2
        refine ⟨q, hq, Subtype.ext ?_⟩
        change (L.val.restrictScalars ℤ) (Polynomial.aeval (⟨x.1, hx⟩ : L) q) = 0
        rw [← Polynomial.aeval_algHom_apply]
        exact hqe⟩
      have hdiff_PL : σ.1 • xL - xL ∈ PL := σ.2 xL
      have hval : (fL (σ.1 • xL - xL)) = y - x := by
        apply Subtype.ext
        change (σ.1 ⟨x.1, hx⟩).1 - x.1 = y.1 - x.1
        rw [hxy]
      rw [← hval]
      exact hdiff_PL
    obtain ⟨τ, hτ_in, hτ_L⟩ := extend_inertia_to_Qbar v Q ψ hψ L σ.1 hσ_in
    apply Subtype.ext
    change (σ.1 zL).1 = z
    rw [← hτ_L zL]
    exact hz_unram τ hτ_in
  -- E is the inertia field of PL in L/ℚ
  have : FiniteDimensional ℚ E := FiniteDimensional.left ℚ E L
  have : FiniteDimensional E L := FiniteDimensional.right ℚ E L
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := NumberField.mk
  let : Algebra (𝓞 E) (𝓞 L) := (NumberField.RingOfIntegers.mapRingHom (algebraMap E L)).toAlgebra
  have : IsScalarTower (𝓞 E) (𝓞 L) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (𝓞 E) E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower ℤ (𝓞 E) (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let PE : Ideal (𝓞 E) := PL.under (𝓞 E)
  have : PL.LiesOver PE := ⟨rfl⟩
  have : PE.IsPrime := Ideal.IsPrime.under (𝓞 E) PL
  have hPE_ne_bot : PE ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpℤ_ne_bot PE
  have : PE.IsMaximal := (Ideal.IsPrime.under (𝓞 E) PL).isMaximal hPE_ne_bot
  have : PE.LiesOver pℤ := by
    rw [Ideal.liesOver_iff]
    exact (Ideal.over_def PL pℤ).trans rfl
  -- Show PE.ramificationIdx ℤ = 1 using HilbertTheory (IsInertiaField + card_inertia_eq_ramificationIdxIn)
  have hram_PE : PE.ramificationIdx ℤ = 1 := by
    have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
      IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
    have : IsGaloisGroup I_L (𝓞 E) (𝓞 L) :=
      IsGaloisGroup.of_isFractionRing I_L (𝓞 E) (𝓞 L) E L
    have : Module.Finite ℤ (𝓞 L) := inferInstance
    have : Module.Finite (𝓞 E) (𝓞 L) := Module.Finite.right ℤ (𝓞 E) (𝓞 L)
    have : Module.Flat ℤ (𝓞 L) := inferInstance
    have : Module.Flat (𝓞 E) (𝓞 L) := inferInstance
    have : Finite (ℤ ⧸ pℤ) := Ring.HasFiniteQuotients.finiteQuotient hpℤ_ne_bot
    have : Finite (𝓞 E ⧸ PE) := Ring.HasFiniteQuotients.finiteQuotient hPE_ne_bot
    have : Finite pℤ.ResidueField :=
      Finite.of_surjective _ pℤ.bijective_algebraMap_quotient_residueField.2
    have : Finite PE.ResidueField :=
      Finite.of_surjective _ PE.bijective_algebraMap_quotient_residueField.2
    have h1 : PL.ramificationIdx ℤ = Nat.card I_L := by
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx pℤ PL (L ≃ₐ[ℚ] L),
        ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) pℤ PL]
    have h2 : PL.ramificationIdx (𝓞 E) = Nat.card (PL.inertia I_L) := by
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx PE PL I_L,
        ← Ideal.card_inertia_eq_ramificationIdxIn (G := I_L) PE PL]
    have h3 : PL.inertia I_L = ⊤ := by
      ext g
      simp only [Subgroup.mem_top, iff_true]
      exact g.2
    have h4 : Nat.card (PL.inertia I_L) = Nat.card I_L := by
      rw [h3, Nat.card_congr Subgroup.topEquiv.toEquiv]
    have htower := Ideal.ramificationIdx_tower (R := ℤ) PE PL
    rw [h1, h2, h4] at htower
    have hpos : 0 < Nat.card I_L := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hpos (by simpa [one_mul] using htower.symm)
  -- In the Dedekind domain 𝓞 E, wE.valuation (p : E) = exp (-1)
  let wE : HeightOneSpectrum (𝓞 E) := ⟨PE, inferInstance, hPE_ne_bot⟩
  let zE : E := ⟨zL, hzL_fixed⟩
  have hzE0 : zE ≠ 0 := fun h0 => hz0 (congrArg (fun w : E => (w.1 : Qbar)) h0)
  have hval_p : wE.valuation E (p.val : E) = Multiplicative.ofAdd (-1 : ℤ) := by
    have hpE_ne : (p.val : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have hspan_ne : (Ideal.span {(p.val : 𝓞 E)} : Ideal (𝓞 E)) ≠ ⊥ := by
      intro hbot
      have hmem : (p.val : 𝓞 E) ∈ (⊥ : Ideal (𝓞 E)) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_bot] at hmem
      exact hpE_ne hmem
    have hcount : wE.intValuationDef (p.val : 𝓞 E) = Multiplicative.ofAdd (-1 : ℤ) := by
      rw [HeightOneSpectrum.intValuationDef_if_neg _ hpE_ne]
      congr 1
      have hram_eq : (Associates.mk wE.asIdeal).count
          (Associates.mk (Ideal.span {(p.val : 𝓞 E)})).factors = PE.ramificationIdx ℤ := by
        have hmap : Ideal.map (algebraMap ℤ (𝓞 E)) pℤ = Ideal.span {(p.val : 𝓞 E)} := by
          simp [pℤ, Ideal.map_span]
        rw [Ideal.count_associates_factors_eq hspan_ne wE.isPrime wE.ne_bot,
          ← hmap, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pℤ PE (hmap.symm ▸ hspan_ne)]
      rw [hram_eq, hram_PE]
      simp
    rw [show (p.val : E) = algebraMap (𝓞 E) E (p.val : 𝓞 E) from rfl,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_apply]
    exact hcount
  -- Get the exact integer valuation m of zE at wE
  have hval_z_ne : wE.valuation E zE ≠ 0 := by simp [hzE0]
  obtain ⟨k_int, hk_int⟩ := WithZero.ne_zero_iff_exists.mp hval_z_ne
  let m : ℤ := -Multiplicative.toAdd k_int
  have hval_ratio : wE.valuation E (zE / (p.val : E) ^ m) = 1 := by
    rw [map_div₀, map_zpow₀, ← hk_int, hval_p]
    change (↑k_int : WithZero (Multiplicative ℤ)) /
      (↑(Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ m = ↑(1 : Multiplicative ℤ)
    rw [← WithZero.coe_zpow, ← WithZero.coe_div, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp [m]
  -- Write zE / p^m = a / b with a, b ∈ 𝓞 E \ PE
  obtain ⟨a, b, hba⟩ := wE.exists_primeCompl_mul_eq_or_mul_eq (zE / (p.val : E) ^ m)
  let fE : 𝓞 E →+* Obar := fL.comp (algebraMap (𝓞 E) (𝓞 L))
  have hb_notQ : fE b.1 ∉ Q := b.2
  have ha_notQ : ∀ (a' b' : 𝓞 E), b' ∉ PE → (b' : E) * (zE / (p.val : E) ^ m) = (a' : E) →
      fE a' ∉ Q := by
    intro a' b' hb' hEq ha'
    have hva : wE.valuation E (a' : E) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem wE a').mpr ha'
    have hvb : wE.valuation E (b' : E) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hb'
    have h1 := congrArg (wE.valuation E) hEq
    rw [map_mul, hvb, hval_ratio, mul_one] at h1
    exact lt_irrefl (1 : WithZero (Multiplicative ℤ)) (h1.symm ▸ hva)
  let embE : E →+* Qbar := (IntermediateField.val L).toRingHom.comp (IntermediateField.val E).toRingHom
  rcases hba with h1 | h2
  · have hEq : (b.1 : E) * (zE / (p.val : E) ^ m) = (a : E) := by rw [mul_comm]; exact h1
    have ha_notQ' : fE a ∉ Q := ha_notQ a b.1 b.2 hEq
    have hψa : ψ (fE a) ≠ 0 := (notMem_Q_iff hψ _).mp ha_notQ'
    have hψb : ψ (fE b.1) ≠ 0 := (notMem_Q_iff hψ _).mp hb_notQ
    refine ⟨m, ψ (fE a) / ψ (fE b.1), div_ne_zero hψa hψb, fE a, fE b.1, hb_notQ, ?_, ?_⟩
    · have hval := congrArg embE hEq
      rw [map_mul, map_div₀, map_zpow₀, map_natCast] at hval
      exact hval
    · field_simp [hψb]
  · -- a * (zE / p^m) = b; here a ∉ PE as well since val(zE / p^m) = 1 and b ∉ PE
    have hEq : (a : E) * (zE / (p.val : E) ^ m) = (b.1 : E) := by rw [mul_comm]; exact h2
    have ha_notPE : a ∉ PE := by
      intro ha_mem
      have hva : wE.valuation E (a : E) < 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact (HeightOneSpectrum.intValuation_lt_one_iff_mem wE a).mpr ha_mem
      have hvb : wE.valuation E (b.1 : E) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_eq_one_iff.mpr b.2
      have h1 := congrArg (wE.valuation E) hEq
      rw [map_mul, hval_ratio, mul_one, hvb] at h1
      exact lt_irrefl (1 : WithZero (Multiplicative ℤ)) (h1 ▸ hva)
    have ha_notQ' : fE a ∉ Q := ha_notPE
    have hψa : ψ (fE a) ≠ 0 := (notMem_Q_iff hψ _).mp ha_notQ'
    have hψb : ψ (fE b.1) ≠ 0 := (notMem_Q_iff hψ _).mp hb_notQ
    refine ⟨m, ψ (fE b.1) / ψ (fE a), div_ne_zero hψb hψa, fE b.1, fE a, ha_notQ', ?_, ?_⟩
    · have hval := congrArg embE hEq
      rw [map_mul, map_div₀, map_zpow₀, map_natCast] at hval
      exact hval
    · field_simp [hψa]

/- ### Section 4: Exact `ℤ`-valuation API on `K_ur` and Euler uniqueness of the node -/

private lemma zpow_prime_res_unique (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {z : Qbar} {m₁ m₂ : ℤ}
    {u₁ u₂ : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (h₁ : resRel Q ψ (z / (((primesEquiv v).val : ℕ) : Qbar) ^ m₁) u₁)
    (h₂ : resRel Q ψ (z / (((primesEquiv v).val : ℕ) : Qbar) ^ m₂) u₂) :
    m₁ = m₂ := by
  let pQ : Qbar := ((primesEquiv v).val : ℕ)
  have hpQ : pQ ≠ 0 := Nat.cast_ne_zero.mpr (primesEquiv v).2.ne_zero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < (m₂ - m₁).toNat := by omega
    have heq : z / pQ ^ m₁ = (z / pQ ^ m₂) * pQ ^ (m₂ - m₁).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ m₂ - m₁), zpow_sub₀ hpQ]
      field_simp [zpow_ne_zero m₁ hpQ, zpow_ne_zero m₂ hpQ]
    have hpow0 : resRel Q ψ (pQ ^ (m₂ - m₁).toNat) 0 := by
      have := res_pow hψ (res_prime_zero v Q ψ hψ) (m₂ - m₁).toNat
      rwa [zero_pow hpos.ne'] at this
    have hres0 := res_mul hψ h₂ hpow0
    rw [← heq, mul_zero] at hres0
    exact hu₁ (res_unique hψ h₁ hres0)
  · have hpos : 0 < (m₁ - m₂).toNat := by omega
    have heq : z / pQ ^ m₂ = (z / pQ ^ m₁) * pQ ^ (m₁ - m₂).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ m₁ - m₂), zpow_sub₀ hpQ]
      field_simp [zpow_ne_zero m₁ hpQ, zpow_ne_zero m₂ hpQ]
    have hpow0 : resRel Q ψ (pQ ^ (m₁ - m₂).toNat) 0 := by
      have := res_pow hψ (res_prime_zero v Q ψ hψ) (m₁ - m₂).toNat
      rwa [zero_pow hpos.ne'] at this
    have hres0 := res_mul hψ h₁ hpow0
    rw [← heq, mul_zero] at hres0
    exact hu₂ (res_unique hψ h₂ hres0)

private noncomputable def uval (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (z : Qbar) : ℤ :=
  if h : IsUnram Q z ∧ z ≠ 0 then
    (unramified_val_int v Q ψ hψ h.1 h.2).choose
  else 0

private lemma uval_spec (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {z : Qbar} (hz_u : IsUnram Q z) (hz0 : z ≠ 0) :
    ∃ u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)),
      u ≠ 0 ∧ resRel Q ψ (z / (((primesEquiv v).val : ℕ) : Qbar) ^ uval v Q ψ hψ z) u := by
  have h : IsUnram Q z ∧ z ≠ 0 := ⟨hz_u, hz0⟩
  simpa only [uval, dif_pos h] using (unramified_val_int v Q ψ hψ hz_u hz0).choose_spec

private lemma uval_eq_of_res (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {z : Qbar} (hz_u : IsUnram Q z) (hz0 : z ≠ 0)
    {m : ℤ} {u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (hu : u ≠ 0) (hr : resRel Q ψ (z / (((primesEquiv v).val : ℕ) : Qbar) ^ m) u) :
    uval v Q ψ hψ z = m := by
  obtain ⟨u₀, hu₀, hr₀⟩ := uval_spec v Q ψ hψ hz_u hz0
  exact zpow_prime_res_unique v Q ψ hψ hu₀ hu hr₀ hr

private lemma uval_mul (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x y : Qbar}
    (hx_u : IsUnram Q x) (hx0 : x ≠ 0) (hy_u : IsUnram Q y) (hy0 : y ≠ 0) :
    uval v Q ψ hψ (x * y) = uval v Q ψ hψ x + uval v Q ψ hψ y := by
  let pQ : Qbar := ((primesEquiv v).val : ℕ)
  have hpQ : pQ ≠ 0 := Nat.cast_ne_zero.mpr (primesEquiv v).2.ne_zero
  obtain ⟨ux, hux, hrx⟩ := uval_spec v Q ψ hψ hx_u hx0
  obtain ⟨uy, huy, hry⟩ := uval_spec v Q ψ hψ hy_u hy0
  apply uval_eq_of_res v Q ψ hψ (isUnram_mul hx_u hy_u) (mul_ne_zero hx0 hy0) (mul_ne_zero hux huy)
  have heq : (x * y) / pQ ^ (uval v Q ψ hψ x + uval v Q ψ hψ y) =
      (x / pQ ^ uval v Q ψ hψ x) * (y / pQ ^ uval v Q ψ hψ y) := by
    rw [zpow_add₀ hpQ, mul_div_mul_comm]
  rw [heq]
  exact res_mul hψ hrx hry

private lemma uval_neg (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x : Qbar} (hx_u : IsUnram Q x) (hx0 : x ≠ 0) :
    uval v Q ψ hψ (-x) = uval v Q ψ hψ x := by
  obtain ⟨ux, hux, hrx⟩ := uval_spec v Q ψ hψ hx_u hx0
  apply uval_eq_of_res v Q ψ hψ (isUnram_neg hx_u) (neg_ne_zero.mpr hx0) (neg_ne_zero.mpr hux)
  simpa only [neg_div] using res_neg hrx

private lemma uval_div (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x y : Qbar}
    (hx_u : IsUnram Q x) (hx0 : x ≠ 0) (hy_u : IsUnram Q y) (hy0 : y ≠ 0) :
    uval v Q ψ hψ (x / y) = uval v Q ψ hψ x - uval v Q ψ hψ y := by
  have hm := uval_mul v Q ψ hψ (isUnram_div hx_u hy_u) (div_ne_zero hx0 hy0) hy_u hy0
  rw [div_mul_cancel₀ _ hy0] at hm
  omega

private lemma uval_prime (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) :
    uval v Q ψ hψ (((primesEquiv v).val : ℕ) : Qbar) = 1 := by
  let pQ : Qbar := ((primesEquiv v).val : ℕ)
  have hpQ : pQ ≠ 0 := Nat.cast_ne_zero.mpr (primesEquiv v).2.ne_zero
  apply uval_eq_of_res v Q ψ hψ (isUnram_natCast Q _) hpQ one_ne_zero
  rw [zpow_one, div_self hpQ]
  exact res_one hψ

private def ValGe (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (x : Qbar) (m : ℤ) : Prop :=
  IsUnram Q x ∧ (x = 0 ∨ m ≤ uval v Q ψ hψ x)

private lemma valGe_zero (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (m : ℤ) : ValGe v Q ψ hψ 0 m :=
  ⟨isUnram_zero Q, Or.inl rfl⟩

private lemma valGe_mono {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x : Qbar} {m₁ m₂ : ℤ}
    (h : ValGe v Q ψ hψ x m₁) (hle : m₂ ≤ m₁) : ValGe v Q ψ hψ x m₂ :=
  ⟨h.1, h.2.imp id (fun h' => hle.trans h')⟩

private lemma valGe_iff_res_div (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x : Qbar} (hx_u : IsUnram Q x) (m : ℤ) :
    ValGe v Q ψ hψ x m ↔ ∃ u, resRel Q ψ (x / (((primesEquiv v).val : ℕ) : Qbar) ^ m) u := by
  let pQ : Qbar := ((primesEquiv v).val : ℕ)
  have hpQ : pQ ≠ 0 := Nat.cast_ne_zero.mpr (primesEquiv v).2.ne_zero
  constructor
  · rintro ⟨_, rfl | hle⟩
    · exact ⟨0, by rw [zero_div]; exact res_zero hψ⟩
    · by_cases hx0 : x = 0
      · subst hx0; exact ⟨0, by rw [zero_div]; exact res_zero hψ⟩
      · obtain ⟨u, _, hru⟩ := uval_spec v Q ψ hψ hx_u hx0
        have heq : x / pQ ^ m = (x / pQ ^ uval v Q ψ hψ x) * pQ ^ (uval v Q ψ hψ x - m).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ uval v Q ψ hψ x - m), zpow_sub₀ hpQ]
          field_simp [zpow_ne_zero m hpQ, zpow_ne_zero (uval v Q ψ hψ x) hpQ]
        rw [heq]
        exact ⟨_, res_mul hψ hru (res_pow hψ (res_prime_zero v Q ψ hψ) _)⟩
  · rintro ⟨u, hru⟩
    refine ⟨hx_u, ?_⟩
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      obtain ⟨u₀, hu₀, hr₀⟩ := uval_spec v Q ψ hψ hx_u hx0
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (m - uval v Q ψ hψ x).toNat := by omega
      have heq : x / pQ ^ uval v Q ψ hψ x =
          (x / pQ ^ m) * pQ ^ (m - uval v Q ψ hψ x).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ m - uval v Q ψ hψ x), zpow_sub₀ hpQ]
        field_simp [zpow_ne_zero m hpQ, zpow_ne_zero (uval v Q ψ hψ x) hpQ]
      have hpow0 : resRel Q ψ (pQ ^ (m - uval v Q ψ hψ x).toNat) 0 := by
        have := res_pow hψ (res_prime_zero v Q ψ hψ) (m - uval v Q ψ hψ x).toNat
        rwa [zero_pow hpos.ne'] at this
      have hres0 := res_mul hψ hru hpow0
      rw [← heq, mul_zero] at hres0
      exact hu₀ (res_unique hψ hr₀ hres0)

private lemma valGe_add {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x y : Qbar} {m : ℤ}
    (hx : ValGe v Q ψ hψ x m) (hy : ValGe v Q ψ hψ y m) :
    ValGe v Q ψ hψ (x + y) m := by
  rw [valGe_iff_res_div v Q ψ hψ (isUnram_add hx.1 hy.1) m]
  obtain ⟨ux, hux⟩ := (valGe_iff_res_div v Q ψ hψ hx.1 m).mp hx
  obtain ⟨uy, huy⟩ := (valGe_iff_res_div v Q ψ hψ hy.1 m).mp hy
  refine ⟨ux + uy, ?_⟩
  rw [add_div]
  exact res_add hψ hux huy

private lemma valGe_neg {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x : Qbar} {m : ℤ}
    (hx : ValGe v Q ψ hψ x m) : ValGe v Q ψ hψ (-x) m := by
  refine ⟨isUnram_neg hx.1, ?_⟩
  rcases hx.2 with rfl | hle
  · exact Or.inl (by simp)
  · by_cases hx0 : x = 0
    · exact Or.inl (by simp [hx0])
    · right; rwa [uval_neg v Q ψ hψ hx.1 hx0]

private lemma valGe_sub {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x y : Qbar} {m : ℤ}
    (hx : ValGe v Q ψ hψ x m) (hy : ValGe v Q ψ hψ y m) :
    ValGe v Q ψ hψ (x - y) m := by
  rw [sub_eq_add_neg]
  exact valGe_add hx (valGe_neg hy)

private lemma valGe_mul {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x y : Qbar} {m₁ m₂ : ℤ}
    (hx : ValGe v Q ψ hψ x m₁) (hy : ValGe v Q ψ hψ y m₂) :
    ValGe v Q ψ hψ (x * y) (m₁ + m₂) := by
  refine ⟨isUnram_mul hx.1 hy.1, ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  right
  rw [uval_mul v Q ψ hψ hx.1 hx0 hy.1 hy0]
  have h1 := hx.2.resolve_left hx0
  have h2 := hy.2.resolve_left hy0
  omega

private lemma valGe_pow {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x : Qbar} {m : ℤ}
    (hx : ValGe v Q ψ hψ x m) (k : ℕ) :
    ValGe v Q ψ hψ (x ^ k) (k * m) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨isUnram_one Q, Or.inr ?_⟩
    have : uval v Q ψ hψ 1 = 0 :=
      uval_eq_of_res v Q ψ hψ (isUnram_one Q) one_ne_zero one_ne_zero (by simpa using res_one hψ)
    simp [this]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact valGe_mul ih hx

private lemma valGe_of_res {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x : Qbar} {u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (hx_u : IsUnram Q x) (hr : resRel Q ψ x u) : ValGe v Q ψ hψ x 0 := by
  rw [valGe_iff_res_div v Q ψ hψ hx_u 0]
  exact ⟨u, by simpa using hr⟩

private lemma valGe_one_iff_res_zero (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x : Qbar} (hx_u : IsUnram Q x) :
    ValGe v Q ψ hψ x 1 ↔ resRel Q ψ x 0 := by
  let pQ : Qbar := ((primesEquiv v).val : ℕ)
  constructor
  · intro h
    obtain ⟨u, hru⟩ := (valGe_iff_res_div v Q ψ hψ hx_u 1).mp h
    have hpQ : pQ ≠ 0 := Nat.cast_ne_zero.mpr (primesEquiv v).2.ne_zero
    have heq : x = (x / pQ ^ (1 : ℤ)) * pQ := by rw [zpow_one, div_mul_cancel₀ _ hpQ]
    rw [heq]
    simpa only [mul_zero] using res_mul hψ hru (res_prime_zero v Q ψ hψ)
  · intro hr0
    refine ⟨hx_u, ?_⟩
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hge0 : 0 ≤ uval v Q ψ hψ x := (valGe_of_res hx_u hr0).2.resolve_left hx0
      by_contra hlt
      have h0 : uval v Q ψ hψ x = 0 := by omega
      obtain ⟨u, hu, hru⟩ := uval_spec v Q ψ hψ hx_u hx0
      rw [h0, zpow_zero, div_one] at hru
      exact hu (res_unique hψ hru hr0)

private lemma uval_eq_zero_of_res_ne_zero (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x : Qbar}
    {u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (hx_u : IsUnram Q x) (hr : resRel Q ψ x u) (hu : u ≠ 0) :
    x ≠ 0 ∧ uval v Q ψ hψ x = 0 := by
  have hx0 : x ≠ 0 := by
    intro h0; subst h0
    exact hu (res_unique hψ hr (res_zero hψ))
  exact ⟨hx0, uval_eq_of_res v Q ψ hψ hx_u hx0 hu (by simpa using hr)⟩

private lemma uval_add_eq_of_lt {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    {hψ : RingHom.ker ψ = Q} {x y : Qbar}
    (hx_u : IsUnram Q x) (hx0 : x ≠ 0) (hy : ValGe v Q ψ hψ y (uval v Q ψ hψ x + 1)) :
    x + y ≠ 0 ∧ uval v Q ψ hψ (x + y) = uval v Q ψ hψ x := by
  have hne : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    have hge := hy.2.resolve_left (by rw [hyx]; exact neg_ne_zero.mpr hx0)
    rw [hyx, uval_neg v Q ψ hψ hx_u hx0] at hge
    omega
  refine ⟨hne, ?_⟩
  have h1 : uval v Q ψ hψ x ≤ uval v Q ψ hψ (x + y) := by
    have hxy := valGe_add ⟨hx_u, Or.inr le_rfl⟩ (valGe_mono hy (by omega))
    exact hxy.2.resolve_left hne
  have h2 : uval v Q ψ hψ (x + y) ≤ uval v Q ψ hψ x := by
    by_contra hgt
    have hge1 : ValGe v Q ψ hψ (x + y) (uval v Q ψ hψ x + 1) := ⟨isUnram_add hx_u hy.1, Or.inr (by omega)⟩
    have hx_ge := valGe_sub hge1 hy
    rw [add_sub_cancel_right] at hx_ge
    have := hx_ge.2.resolve_left hx0
    omega
  omega

-- Euler identity: uniqueness of the singular point of a nodal Weierstrass curve in any characteristic
private lemma nodal_unique_singular {F : Type*} [Field F] (D : WeierstrassCurve F)
    {u₀ w₀ u w : F}
    (h0_eq : D.toAffine.Equation u₀ w₀) (h0_ns : ¬ D.toAffine.Nonsingular u₀ w₀)
    (h_eq : D.toAffine.Equation u w) (h_ns : ¬ D.toAffine.Nonsingular u w) :
    u = u₀ ∧ w = w₀ := by
  rw [Affine.nonsingular_iff', not_and_or] at h0_ns h_ns
  have h0_der : D.a₁ * w₀ - (3 * u₀ ^ 2 + 2 * D.a₂ * u₀ + D.a₄) = 0 ∧ 2 * w₀ + D.a₁ * u₀ + D.a₃ = 0 := by
    rcases h0_ns with hne | hd
    · exact (hne h0_eq).elim
    · push Not at hd; exact hd
  have h_der : D.a₁ * w - (3 * u ^ 2 + 2 * D.a₂ * u + D.a₄) = 0 ∧ 2 * w + D.a₁ * u + D.a₃ = 0 := by
    rcases h_ns with hne | hd
    · exact (hne h_eq).elim
    · push Not at hd; exact hd
  rw [Affine.equation_iff] at h0_eq h_eq
  -- Shift by (u₀, w₀): set x = u - u₀, y = w - w₀; Euler identity gives x^3 = 0, hence x = 0 and y^2 = 0
  set x := u - u₀
  set y := w - w₀
  have hx3 : x ^ 3 = 0 := by
    have hF0 : w₀ ^ 2 + D.a₁ * u₀ * w₀ + D.a₃ * w₀ - (u₀ ^ 3 + D.a₂ * u₀ ^ 2 + D.a₄ * u₀ + D.a₆) = 0 :=
      sub_eq_zero.mpr h0_eq
    have hF : w ^ 2 + D.a₁ * u * w + D.a₃ * w - (u ^ 3 + D.a₂ * u ^ 2 + D.a₄ * u + D.a₆) = 0 :=
      sub_eq_zero.mpr h_eq
    have hFx0 : D.a₁ * w₀ - (3 * u₀ ^ 2 + 2 * D.a₂ * u₀ + D.a₄) = 0 := h0_der.1
    have hFy0 : 2 * w₀ + D.a₁ * u₀ + D.a₃ = 0 := h0_der.2
    have hFx : D.a₁ * w - (3 * u ^ 2 + 2 * D.a₂ * u + D.a₄) = 0 := h_der.1
    have hFy : 2 * w + D.a₁ * u + D.a₃ = 0 := h_der.2
    linear_combination -x * hFx - x * hFx0 - y * hFy - y * hFy0 + 2 * hF - 2 * hF0
  have hx0 : x = 0 := eq_zero_of_pow_eq_zero hx3
  have hu : u = u₀ := sub_eq_zero.mp hx0
  rw [hu] at h_eq
  have hy2 : y ^ 2 = 0 := by
    have hF0 : w₀ ^ 2 + D.a₁ * u₀ * w₀ + D.a₃ * w₀ - (u₀ ^ 3 + D.a₂ * u₀ ^ 2 + D.a₄ * u₀ + D.a₆) = 0 :=
      sub_eq_zero.mpr h0_eq
    have hF : w ^ 2 + D.a₁ * u₀ * w + D.a₃ * w - (u₀ ^ 3 + D.a₂ * u₀ ^ 2 + D.a₄ * u₀ + D.a₆) = 0 :=
      sub_eq_zero.mpr h_eq
    have hFy0 : 2 * w₀ + D.a₁ * u₀ + D.a₃ = 0 := h0_der.2
    linear_combination hF - hF0 - y * hFy0
  have hy0 : y = 0 := eq_zero_of_pow_eq_zero hy2
  exact ⟨hu, sub_eq_zero.mp hy0⟩

/- ### Section 5: 2-variable Hensel lift of the node and formal branch factorization mod `X^{n+1}` -/

-- 2-variable Newton/Hensel lift in K_ur for F_x(r, s) = 0 and F_y(r, s) = 0
private lemma hensel_node_shift (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (a₁ a₂ a₃ a₄ : Qbar)
    (ha₁ : ValGe v Q ψ hψ a₁ 0) (ha₂ : ValGe v Q ψ hψ a₂ 0)
    (_ha₃ : ValGe v Q ψ hψ a₃ 0) (_ha₄ : ValGe v Q ψ hψ a₄ 0)
    (r₀ s₀ : Qbar) (hr₀ : ValGe v Q ψ hψ r₀ 0) (hs₀ : ValGe v Q ψ hψ s₀ 0)
    (hFx0 : ValGe v Q ψ hψ (a₁ * s₀ - (3 * r₀ ^ 2 + 2 * a₂ * r₀ + a₄)) 1)
    (hFy0 : ValGe v Q ψ hψ (2 * s₀ + a₁ * r₀ + a₃) 1)
    (hb₂_unit : a₁ ^ 2 + 4 * a₂ + 12 * r₀ ≠ 0 ∧ uval v Q ψ hψ (a₁ ^ 2 + 4 * a₂ + 12 * r₀) = 0)
    (N : ℕ) :
    ∃ r s : Qbar,
      ValGe v Q ψ hψ (r - r₀) 1 ∧ ValGe v Q ψ hψ (s - s₀) 1 ∧
      ValGe v Q ψ hψ (a₁ * s - (3 * r ^ 2 + 2 * a₂ * r + a₄)) (N + 1) ∧
      ValGe v Q ψ hψ (2 * s + a₁ * r + a₃) (N + 1) := by
  induction N with
  | zero =>
    exact ⟨r₀, s₀, by simpa using valGe_zero v Q ψ hψ 1, by simpa using valGe_zero v Q ψ hψ 1, hFx0, hFy0⟩
  | succ m ih =>
    obtain ⟨r, s, hrr, hss, hFx, hFy⟩ := ih
    have hr0 : ValGe v Q ψ hψ r 0 := by
      have := valGe_add (valGe_mono hrr (by omega)) hr₀
      simpa using this
    have hs0 : ValGe v Q ψ hψ s 0 := by
      have := valGe_add (valGe_mono hss (by omega)) hs₀
      simpa using this
    -- Jacobian J = [[-6 r - 2 a₂, a₁], [a₁, 2]], det(J) = -(a₁^2 + 4 a₂ + 12 r)
    set detJ := -(a₁ ^ 2 + 4 * a₂ + 12 * r)
    have hdet_eq : -detJ = (a₁ ^ 2 + 4 * a₂ + 12 * r₀) + 12 * (r - r₀) := by simp [detJ]; ring
    have h12 : ValGe v Q ψ hψ (12 * (r - r₀)) 1 := by
      have h12_0 : ValGe v Q ψ hψ (12 : Qbar) 0 := valGe_of_res (isUnram_natCast Q 12) (res_natCast hψ 12)
      simpa using valGe_mul h12_0 hrr
    have hdet_neg := uval_add_eq_of_lt
      (by simpa only [Nat.cast_ofNat] using
        (isUnram_add (isUnram_add (isUnram_pow ha₁.1 2) (isUnram_mul (isUnram_natCast Q 4) ha₂.1))
          (isUnram_mul (isUnram_natCast Q 12) hr₀.1)))
      hb₂_unit.1 (by rw [hb₂_unit.2]; exact h12)
    rw [← hdet_eq] at hdet_neg
    have hdet_u : IsUnram Q detJ :=
      isUnram_neg (isUnram_add (isUnram_add (isUnram_pow ha₁.1 2)
        (isUnram_mul (isUnram_natCast Q 4) ha₂.1)) (isUnram_mul (isUnram_natCast Q 12) hr0.1))
    have hdet_ne : detJ ≠ 0 := neg_ne_zero.mp hdet_neg.1
    have hdet_val : uval v Q ψ hψ detJ = 0 := by
      have := uval_neg v Q ψ hψ hdet_u hdet_ne
      rw [hdet_neg.2, hb₂_unit.2] at this
      exact this.symm
    set fx := a₁ * s - (3 * r ^ 2 + 2 * a₂ * r + a₄)
    set fy := 2 * s + a₁ * r + a₃
    -- Newton step: [dr, ds] = - J^{-1} [fx, fy]
    -- J^{-1} = (1/detJ) * [[2, -a₁], [-a₁, -6 r - 2 a₂]]
    let dr := -(2 * fx - a₁ * fy) / detJ
    let ds := -(-a₁ * fx + (-6 * r - 2 * a₂) * fy) / detJ
    have hnum_dr : ValGe v Q ψ hψ (-(2 * fx - a₁ * fy)) (m + 1) := by
      have h2 : ValGe v Q ψ hψ (2 : Qbar) 0 := valGe_of_res (isUnram_natCast Q 2) (res_natCast hψ 2)
      exact valGe_neg (valGe_sub (by simpa using valGe_mul h2 hFx) (by simpa using valGe_mul ha₁ hFy))
    have hnum_ds : ValGe v Q ψ hψ (-(-a₁ * fx + (-6 * r - 2 * a₂) * fy)) (m + 1) := by
      have h6 : ValGe v Q ψ hψ (6 : Qbar) 0 := valGe_of_res (isUnram_natCast Q 6) (res_natCast hψ 6)
      have h2 : ValGe v Q ψ hψ (2 : Qbar) 0 := valGe_of_res (isUnram_natCast Q 2) (res_natCast hψ 2)
      have hcoeff : ValGe v Q ψ hψ (-6 * r - 2 * a₂) 0 := by
        have h6r : ValGe v Q ψ hψ (-6 * r) 0 := by
          simpa [neg_mul] using valGe_neg (valGe_mul h6 hr0)
        exact valGe_sub h6r (by simpa using valGe_mul h2 ha₂)
      exact valGe_neg (valGe_add (by simpa [neg_mul] using valGe_mul (valGe_neg ha₁) hFx)
        (by simpa using valGe_mul hcoeff hFy))
    have hdr : ValGe v Q ψ hψ dr (m + 1) := by
      refine ⟨isUnram_div hnum_dr.1 hdet_u, ?_⟩
      by_cases h0 : dr = 0
      · exact Or.inl h0
      · right
        have hn0 : -(2 * fx - a₁ * fy) ≠ 0 := fun h => h0 (by simp [dr, h])
        rw [uval_div v Q ψ hψ hnum_dr.1 hn0 hdet_u hdet_ne, hdet_val, sub_zero]
        exact hnum_dr.2.resolve_left hn0
    have hds : ValGe v Q ψ hψ ds (m + 1) := by
      refine ⟨isUnram_div hnum_ds.1 hdet_u, ?_⟩
      by_cases h0 : ds = 0
      · exact Or.inl h0
      · right
        have hn0 : -(-a₁ * fx + (-6 * r - 2 * a₂) * fy) ≠ 0 :=
          fun h => h0 (by dsimp only [ds]; rw [h, zero_div])
        rw [uval_div v Q ψ hψ hnum_ds.1 hn0 hdet_u hdet_ne, hdet_val, sub_zero]
        exact hnum_ds.2.resolve_left hn0
    refine ⟨r + dr, s + ds, ?_, ?_, ?_, ?_⟩
    · have : r + dr - r₀ = (r - r₀) + dr := by ring
      rw [this]; exact valGe_add hrr (valGe_mono hdr (by omega))
    · have : s + ds - s₀ = (s - s₀) + ds := by ring
      rw [this]; exact valGe_add hss (valGe_mono hds (by omega))
    · -- F_x(r + dr, s + ds) = -3 * dr^2 (all linear terms cancel!)
      have hFx_new : a₁ * (s + ds) - (3 * (r + dr) ^ 2 + 2 * a₂ * (r + dr) + a₄) = -3 * dr ^ 2 := by
        dsimp only [dr, ds]
        field_simp [hdet_ne]
        dsimp only [detJ, fx, fy]
        ring
      rw [hFx_new]
      have h3 : ValGe v Q ψ hψ (-3 : Qbar) 0 :=
        valGe_neg (valGe_of_res (isUnram_natCast Q 3) (res_natCast hψ 3))
      have hdr2 : ValGe v Q ψ hψ (dr ^ 2) (2 * ((m : ℤ) + 1)) := valGe_pow hdr 2
      have := valGe_mul h3 hdr2
      exact valGe_mono this (by omega)
    · -- F_y(r + dr, s + ds) = 0 identically!
      have hFy_new : 2 * (s + ds) + a₁ * (r + dr) + a₃ = 0 := by
        dsimp only [dr, ds]
        field_simp [hdet_ne]
        dsimp only [detJ, fx, fy]
        ring
      rw [hFy_new]
      exact valGe_zero v Q ψ hψ (m + 1 + 1)

-- Formal branch lift: for any x with ValGe x 1 and any N, lift α(x) in K_ur solving T^2 + a₁ T - (a₂ + x) ≡ 0 (mod p^N)
private lemma hensel_branch_at_x (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (a₁ a₂ α₀ : Qbar)
    (ha₁ : ValGe v Q ψ hψ a₁ 0) (_ha₂ : ValGe v Q ψ hψ a₂ 0) (hα₀ : ValGe v Q ψ hψ α₀ 0)
    (hroot0 : ValGe v Q ψ hψ (α₀ ^ 2 + a₁ * α₀ - a₂) 1)
    (hder0 : 2 * α₀ + a₁ ≠ 0 ∧ uval v Q ψ hψ (2 * α₀ + a₁) = 0)
    (x : Qbar) (hx : ValGe v Q ψ hψ x 1) (N : ℕ) :
    ∃ α : Qbar,
      ValGe v Q ψ hψ (α - α₀) 1 ∧
      ValGe v Q ψ hψ (α ^ 2 + a₁ * α - (a₂ + x)) (N + 1) := by
  induction N with
  | zero =>
    refine ⟨α₀, by simpa using valGe_zero v Q ψ hψ 1, ?_⟩
    have : α₀ ^ 2 + a₁ * α₀ - (a₂ + x) = (α₀ ^ 2 + a₁ * α₀ - a₂) - x := by ring
    rw [this]; exact valGe_sub hroot0 hx
  | succ m ih =>
    obtain ⟨α, hα_diff, hα_eq⟩ := ih
    have hα0 : ValGe v Q ψ hψ α 0 := by
      have := valGe_add (valGe_mono hα_diff (by omega)) hα₀
      simpa using this
    set d := 2 * α + a₁
    have hd_eq : d = (2 * α₀ + a₁) + 2 * (α - α₀) := by simp [d]; ring
    have h2diff : ValGe v Q ψ hψ (2 * (α - α₀)) 1 := by
      have h2 : ValGe v Q ψ hψ (2 : Qbar) 0 := valGe_of_res (isUnram_natCast Q 2) (res_natCast hψ 2)
      simpa using valGe_mul h2 hα_diff
    have hd_unit := uval_add_eq_of_lt
      (by simpa only [Nat.cast_ofNat] using isUnram_add (isUnram_mul (isUnram_natCast Q 2) hα₀.1) ha₁.1)
      hder0.1 (by rw [hder0.2]; exact h2diff)
    rw [← hd_eq] at hd_unit
    have hd_u : IsUnram Q d := isUnram_add (isUnram_mul (isUnram_natCast Q 2) hα0.1) ha₁.1
    set f := α ^ 2 + a₁ * α - (a₂ + x)
    let δ := -f / d
    have hδ : ValGe v Q ψ hψ δ (m + 1) := by
      refine ⟨isUnram_div (isUnram_neg hα_eq.1) hd_u, ?_⟩
      by_cases h0 : δ = 0
      · exact Or.inl h0
      · right
        have hf0 : -f ≠ 0 := fun h => h0 (by simp [δ, h])
        rw [uval_div v Q ψ hψ (isUnram_neg hα_eq.1) hf0 hd_u hd_unit.1, hd_unit.2, hder0.2, sub_zero]
        exact (valGe_neg hα_eq).2.resolve_left hf0
    refine ⟨α + δ, ?_, ?_⟩
    · have : α + δ - α₀ = (α - α₀) + δ := by ring
      rw [this]; exact valGe_add hα_diff (valGe_mono hδ (by omega))
    · have hnew : (α + δ) ^ 2 + a₁ * (α + δ) - (a₂ + x) = δ ^ 2 := by
        dsimp only [δ]
        field_simp [hd_unit.1]
        dsimp only [d, f]
        ring
      rw [hnew]
      exact valGe_mono (valGe_pow hδ 2) (by omega)

-- Even simpler: for x with ValGe x k (k ≥ 1), the deviation α - α₀ has ValGe (α - α₀) k whenever α₀ is lifted mod p^{n+1}
private lemma hensel_alpha0_lift (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (a₁ a₂ α₀ : Qbar)
    (ha₁ : ValGe v Q ψ hψ a₁ 0) (_ha₂ : ValGe v Q ψ hψ a₂ 0) (hα₀ : ValGe v Q ψ hψ α₀ 0)
    (hroot0 : ValGe v Q ψ hψ (α₀ ^ 2 + a₁ * α₀ - a₂) 1)
    (hder0 : 2 * α₀ + a₁ ≠ 0 ∧ uval v Q ψ hψ (2 * α₀ + a₁) = 0)
    (N : ℕ) :
    ∃ α : Qbar,
      ValGe v Q ψ hψ (α - α₀) 1 ∧
      ValGe v Q ψ hψ (α ^ 2 + a₁ * α - a₂) (N + 1) := by
  simpa using hensel_branch_at_x v Q ψ hψ a₁ a₂ α₀ ha₁ _ha₂ hα₀ hroot0 hder0 0 (valGe_zero v Q ψ hψ 1) N

/- ### Section 6: Chord valuation contradiction and assembly of the finite representative list `L` -/

private lemma shifted_equation {F : Type*} [CommRing F] (W : WeierstrassCurve F) (r s x' y' : F) :
    let a₁' := W.a₁
    let a₂' := W.a₂ + 3 * r
    let a₃' := W.a₃ + W.a₁ * r + 2 * s
    let a₄' := W.a₄ - W.a₁ * s + 2 * W.a₂ * r + 3 * r ^ 2
    let a₆' := W.a₆ + W.a₄ * r + W.a₂ * r ^ 2 + r ^ 3 - s ^ 2 - W.a₁ * r * s - W.a₃ * s
    ((y' + s) ^ 2 + W.a₁ * (x' + r) * (y' + s) + W.a₃ * (y' + s) =
      (x' + r) ^ 3 + W.a₂ * (x' + r) ^ 2 + W.a₄ * (x' + r) + W.a₆) ↔
    (y' ^ 2 + a₁' * x' * y' + a₃' * y' = x' ^ 3 + a₂' * x' ^ 2 + a₄' * x' + a₆') := by
  constructor <;> intro h <;> linear_combination h

private lemma shifted_Δ_eq {F : Type*} [CommRing F] (W : WeierstrassCurve F) (r s : F) :
    let W' : WeierstrassCurve F :=
      ⟨W.a₁, W.a₂ + 3 * r, W.a₃ + W.a₁ * r + 2 * s,
       W.a₄ - W.a₁ * s + 2 * W.a₂ * r + 3 * r ^ 2,
       W.a₆ + W.a₄ * r + W.a₂ * r ^ 2 + r ^ 3 - s ^ 2 - W.a₁ * r * s - W.a₃ * s⟩
    W'.Δ = W.Δ := by
  dsimp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma shifted_c₄_eq {F : Type*} [CommRing F] (W : WeierstrassCurve F) (r s : F) :
    let W' : WeierstrassCurve F :=
      ⟨W.a₁, W.a₂ + 3 * r, W.a₃ + W.a₁ * r + 2 * s,
       W.a₄ - W.a₁ * s + 2 * W.a₂ * r + 3 * r ^ 2,
       W.a₆ + W.a₄ * r + W.a₂ * r ^ 2 + r ^ 3 - s ^ 2 - W.a₁ * r * s - W.a₃ * s⟩
    W'.c₄ = W.c₄ := by
  dsimp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

private lemma shifted_b₂_eq {F : Type*} [CommRing F] (W : WeierstrassCurve F) (r s : F) :
    let W' : WeierstrassCurve F :=
      ⟨W.a₁, W.a₂ + 3 * r, W.a₃ + W.a₁ * r + 2 * s,
       W.a₄ - W.a₁ * s + 2 * W.a₂ * r + 3 * r ^ 2,
       W.a₆ + W.a₄ * r + W.a₂ * r ^ 2 + r ^ 3 - s ^ 2 - W.a₁ * r * s - W.a₃ * s⟩
    W'.b₂ = W.a₁ ^ 2 + 4 * W.a₂ + 12 * r := by
  dsimp only [WeierstrassCurve.b₂]
  ring

private lemma mult_comp_chord_good
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ)
    (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (r s : Qbar) (u₀ w₀ : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (n : ℕ) (α₀ : Qbar)
    (ha₁_res : resRel Q ψ (W.baseChange Qbar).a₁ (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).a₁)
    (ha₂_res : resRel Q ψ (W.baseChange Qbar).a₂ (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).a₂)
    (ha₃_res : resRel Q ψ (W.baseChange Qbar).a₃ (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).a₃)
    (ha₄_res : resRel Q ψ (W.baseChange Qbar).a₄ (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).a₄)
    (ha₆_res : resRel Q ψ (W.baseChange Qbar).a₆ (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).a₆)
    (ha₁_ge : ValGe v Q ψ hψ (W.baseChange Qbar).a₁ 0)
    (ha₂_ge : ValGe v Q ψ hψ (W.baseChange Qbar).a₂ 0)
    (ha₃_ge : ValGe v Q ψ hψ (W.baseChange Qbar).a₃ 0)
    (ha₄_ge : ValGe v Q ψ hψ (W.baseChange Qbar).a₄ 0)
    (h0_eq : (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).toAffine.Equation u₀ w₀)
    (hsing₀ : ¬ (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).toAffine.Nonsingular u₀ w₀)
    (hr_res : resRel Q ψ r u₀) (hr_u : IsUnram Q r) (hs_u : IsUnram Q s)
    (W' : WeierstrassCurve Qbar)
    (hW'_def : W' = ⟨(W.baseChange Qbar).a₁, (W.baseChange Qbar).a₂ + 3 * r,
      (W.baseChange Qbar).a₃ + (W.baseChange Qbar).a₁ * r + 2 * s,
      (W.baseChange Qbar).a₄ - (W.baseChange Qbar).a₁ * s + 2 * (W.baseChange Qbar).a₂ * r + 3 * r ^ 2,
      (W.baseChange Qbar).a₆ + (W.baseChange Qbar).a₄ * r + (W.baseChange Qbar).a₂ * r ^ 2 + r ^ 3 -
        s ^ 2 - (W.baseChange Qbar).a₁ * r * s - (W.baseChange Qbar).a₃ * s⟩)
    (hW'a₁_ge : ValGe v Q ψ hψ W'.a₁ 0)
    (hW'a₂_ge : ValGe v Q ψ hψ W'.a₂ 0)
    (hW'a₃_ge : ValGe v Q ψ hψ W'.a₃ (n + 1))
    (hW'a₄_ge : ValGe v Q ψ hψ W'.a₄ (n + 1))
    (hα₀_u : IsUnram Q α₀)
    (hα₀_ge : ValGe v Q ψ hψ α₀ 0)
    (hα₀_eq : ValGe v Q ψ hψ (α₀ ^ 2 + W'.a₁ * α₀ - W'.a₂) (n + 1))
    (hαβ_unit : α₀ - (-W'.a₁ - α₀) ≠ 0 ∧ uval v Q ψ hψ (α₀ - (-W'.a₁ - α₀)) = 0)
    (hβα_unit : (-W'.a₁ - α₀) - α₀ ≠ 0 ∧ uval v Q ψ hψ ((-W'.a₁ - α₀) - α₀) = 0)
    (hα_dev : ∀ {α x' : Qbar} {m : ℤ}, 1 ≤ m → m ≤ n + 1 →
      ValGe v Q ψ hψ (α - α₀) 1 →
      ValGe v Q ψ hψ (α ^ 2 + W'.a₁ * α - (W'.a₂ + x')) (n + 1) →
      ValGe v Q ψ hψ x' m →
      ValGe v Q ψ hψ (α - α₀) m)
    (P₁ P₂ : (W.toAffine.baseChange Qbar).Point) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (x₁ y₁ : Qbar) (h₁ : (W.toAffine.baseChange Qbar).Nonsingular x₁ y₁)
    (hP₁ : P₁ = Affine.Point.some x₁ y₁ h₁)
    (hx₁' : ValGe v Q ψ hψ (x₁ - r) 1) (hy₁' : ValGe v Q ψ hψ (y₁ - s) 1)
    (hbr₁ : ∃ α₁, ValGe v Q ψ hψ (α₁ - α₀) 1 ∧
      ValGe v Q ψ hψ (α₁ ^ 2 + W'.a₁ * α₁ - (W'.a₂ + (x₁ - r))) (n + 1) ∧
      (y₁ - s) - (x₁ - r) * α₁ ≠ 0 ∧ uval v Q ψ hψ ((y₁ - s) - (x₁ - r) * α₁) = (k : ℤ) ∧
      (y₁ - s) - (x₁ - r) * (-W'.a₁ - α₁) ≠ 0 ∧
        uval v Q ψ hψ ((y₁ - s) - (x₁ - r) * (-W'.a₁ - α₁)) = ((n - k : ℕ) : ℤ))
    (x₂ y₂ : Qbar) (h₂ : (W.toAffine.baseChange Qbar).Nonsingular x₂ y₂)
    (hP₂ : P₂ = Affine.Point.some x₂ y₂ h₂)
    (hx₂' : ValGe v Q ψ hψ (x₂ - r) 1) (hy₂' : ValGe v Q ψ hψ (y₂ - s) 1)
    (hbr₂ : ∃ α₂, ValGe v Q ψ hψ (α₂ - α₀) 1 ∧
      ValGe v Q ψ hψ (α₂ ^ 2 + W'.a₁ * α₂ - (W'.a₂ + (x₂ - r))) (n + 1) ∧
      (y₂ - s) - (x₂ - r) * α₂ ≠ 0 ∧ uval v Q ψ hψ ((y₂ - s) - (x₂ - r) * α₂) = (k : ℤ) ∧
      (y₂ - s) - (x₂ - r) * (-W'.a₁ - α₂) ≠ 0 ∧
        uval v Q ψ hψ ((y₂ - s) - (x₂ - r) * (-W'.a₁ - α₂)) = ((n - k : ℕ) : ℤ)) :
    ∀ x y h u w, P₁ - P₂ = Affine.Point.some x y h → resRel Q ψ x u → resRel Q ψ y w →
      (D.toAffine.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).Nonsingular u w := by
  let kbar := AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let DK : WeierstrassCurve kbar := D.baseChange kbar
  let WQ : WeierstrassCurve Qbar := W.baseChange Qbar
  let β₀ : Qbar := -W'.a₁ - α₀
  have hβ₀_ge : ValGe v Q ψ hψ β₀ 0 := valGe_sub (valGe_neg hW'a₁_ge) hα₀_ge
  obtain ⟨α₁, hα₁_d, hα₁_e, hu₁_ne, hu₁_v, hw₁_ne, hw₁_v⟩ := hbr₁
  obtain ⟨α₂, hα₂_d, hα₂_e, hu₂_ne, hu₂_v, hw₂_ne, hw₂_v⟩ := hbr₂
  by_cases hPeq : P₁ = P₂
  · subst hPeq; rw [sub_self]
    intro x y h u w h0; cases h0
  set x₁' := x₁ - r; set y₁' := y₁ - s
  set x₂' := x₂ - r; set y₂' := y₂ - s
  have hP₂_neg : -P₂ = Affine.Point.some x₂ ((W.toAffine.baseChange Qbar).negY x₂ y₂)
      ((Affine.nonsingular_neg ..).mpr h₂) := by
    rw [hP₂]; rfl
  set y₂n := (W.toAffine.baseChange Qbar).negY x₂ y₂
  set y₂n' := y₂n - s
  have hy₂n'_eq : y₂n' = -y₂' - W'.a₁ * x₂' - W'.a₃ := by
    rw [hW'_def]
    dsimp only [y₂n', y₂n, x₂', y₂', Affine.negY]
    ring
  have hxy_nneg : ¬(x₁ = x₂ ∧ y₁ = (W.toAffine.baseChange Qbar).negY x₂ y₂n) := by
    rintro ⟨hx12, hy12⟩
    rw [Affine.negY_negY] at hy12
    apply hPeq
    rw [hP₁, hP₂]
    congr 1
  let lam := (W.toAffine.baseChange Qbar).slope x₁ x₂ y₁ y₂n
  have hsub_eq : P₁ - P₂ = Affine.Point.some
      ((W.toAffine.baseChange Qbar).addX x₁ x₂ lam)
      ((W.toAffine.baseChange Qbar).addY x₁ x₂ y₁ lam)
      (Affine.nonsingular_add h₁ ((Affine.nonsingular_neg ..).mpr h₂) hxy_nneg) := by
    rw [sub_eq_add_neg, hP₁, hP₂_neg]
    exact Affine.Point.add_some hxy_nneg
  intro x₃ y₃ h₃ u₃ w₃ hP₃ hx₃_res hy₃_res
  rw [hsub_eq] at hP₃
  have hx₃_eq : x₃ = (W.toAffine.baseChange Qbar).addX x₁ x₂ lam := (Affine.Point.some.inj hP₃).1.symm
  by_contra hsing₃
  have h₃_eq : DK.toAffine.Equation u₃ w₃ := by
    rw [Affine.equation_iff]
    have hweq := h₃.left; rw [Affine.equation_iff] at hweq
    have hL := res_add hψ (res_add hψ (res_pow hψ hy₃_res 2)
      (res_mul hψ (res_mul hψ ha₁_res hx₃_res) hy₃_res)) (res_mul hψ ha₃_res hy₃_res)
    have hR := res_add hψ (res_add hψ (res_add hψ (res_pow hψ hx₃_res 3)
      (res_mul hψ ha₂_res (res_pow hψ hx₃_res 2))) (res_mul hψ ha₄_res hx₃_res)) ha₆_res
    change resRel Q ψ (y₃ ^ 2 + WQ.a₁ * x₃ * y₃ + WQ.a₃ * y₃) _ at hL
    change resRel Q ψ (x₃ ^ 3 + WQ.a₂ * x₃ ^ 2 + WQ.a₄ * x₃ + WQ.a₆) _ at hR
    rw [hweq] at hL
    exact res_unique hψ hL hR
  have ⟨hu₃, hw₃⟩ := nodal_unique_singular DK h0_eq hsing₀ h₃_eq hsing₃
  subst hu₃; subst hw₃
  have hx₁_u : IsUnram Q x₁ := by
    have : x₁ = x₁' + r := by simp [x₁']
    rw [this]; exact isUnram_add hx₁'.1 hr_u
  have hy₁_u : IsUnram Q y₁ := by
    have : y₁ = y₁' + s := by simp [y₁']
    rw [this]; exact isUnram_add hy₁'.1 hs_u
  have hx₂_u : IsUnram Q x₂ := by
    have : x₂ = x₂' + r := by simp [x₂']
    rw [this]; exact isUnram_add hx₂'.1 hr_u
  have hy₂_u : IsUnram Q y₂ := by
    have : y₂ = y₂' + s := by simp [y₂']
    rw [this]; exact isUnram_add hy₂'.1 hs_u
  have hy₂n_u : IsUnram Q y₂n := by
    dsimp only [y₂n, Affine.negY]
    exact isUnram_sub (isUnram_sub (isUnram_neg hy₂_u) (isUnram_mul ha₁_ge.1 hx₂_u)) ha₃_ge.1
  have hlam_u : IsUnram Q lam := by
    dsimp only [lam]
    by_cases hx12 : x₁ = x₂
    · have hy12 : y₁ ≠ (W.toAffine.baseChange Qbar).negY x₂ y₂n := fun h => hxy_nneg ⟨hx12, h⟩
      rw [Affine.slope_of_Y_ne hx12 hy12]
      refine isUnram_div ?_ ?_
      · exact isUnram_sub (isUnram_add (isUnram_add
          (isUnram_mul (isUnram_natCast Q 3) (isUnram_pow hx₁_u 2))
          (isUnram_mul (isUnram_mul (isUnram_natCast Q 2) ha₂_ge.1) hx₁_u)) ha₄_ge.1)
          (isUnram_mul ha₁_ge.1 hy₁_u)
      · exact isUnram_sub hy₁_u (by
          dsimp only [Affine.negY]
          exact isUnram_sub (isUnram_sub (isUnram_neg hy₁_u) (isUnram_mul ha₁_ge.1 hx₁_u)) ha₃_ge.1)
    · rw [Affine.slope_of_X_ne hx12]
      exact isUnram_div (isUnram_sub hy₁_u hy₂n_u) (isUnram_sub hx₁_u hx₂_u)
  have hx₃'_ge1 : ValGe v Q ψ hψ (x₃ - r) 1 := by
    have hx₃_u : IsUnram Q x₃ := by
      rw [hx₃_eq]; dsimp only [Affine.addX]
      exact isUnram_sub (isUnram_sub (isUnram_sub (isUnram_add (isUnram_pow hlam_u 2)
        (isUnram_mul ha₁_ge.1 hlam_u)) ha₂_ge.1) hx₁_u) hx₂_u
    rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_sub hx₃_u hr_u)]
    simpa using res_sub hψ hx₃_res hr_res
  have hlam_quad : ValGe v Q ψ hψ (lam ^ 2 + W'.a₁ * lam - W'.a₂) 1 := by
    have hq : lam ^ 2 + W'.a₁ * lam - W'.a₂ = (x₃ - r) + x₁' + x₂' := by
      rw [hx₃_eq, hW'_def]; dsimp only [Affine.addX, x₁', x₂']; ring
    rw [hq]; exact valGe_add (valGe_add hx₃'_ge1 hx₁') hx₂'
  have hlam_ge0 : ValGe v Q ψ hψ lam 0 := by
    refine ⟨hlam_u, ?_⟩
    by_cases hlam0 : lam = 0
    · exact Or.inl hlam0
    · right
      by_contra hlt
      push Not at hlt
      have hlam2_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam0
      have hlam2_v : uval v Q ψ hψ (lam ^ 2) = 2 * uval v Q ψ hψ lam := by
        rw [sq, uval_mul v Q ψ hψ hlam_u hlam0 hlam_u hlam0]; omega
      have hrest : ValGe v Q ψ hψ (W'.a₁ * lam - W'.a₂) (2 * uval v Q ψ hψ lam + 1) := by
        have ha1lam : ValGe v Q ψ hψ (W'.a₁ * lam) (0 + uval v Q ψ hψ lam) :=
          valGe_mul hW'a₁_ge ⟨hlam_u, Or.inr le_rfl⟩
        exact valGe_sub (valGe_mono ha1lam (by omega)) (valGe_mono hW'a₂_ge (by omega))
      have hsum := uval_add_eq_of_lt (isUnram_pow hlam_u 2) hlam2_ne (by rw [hlam2_v]; exact hrest)
      have hrew : lam ^ 2 + (W'.a₁ * lam - W'.a₂) = lam ^ 2 + W'.a₁ * lam - W'.a₂ := by ring
      rw [hrew] at hsum
      have hge1 := hlam_quad.2.resolve_left hsum.1
      rw [hsum.2, hlam2_v] at hge1
      omega
  have hlam_split : ValGe v Q ψ hψ (lam - α₀) 1 ∨ ValGe v Q ψ hψ (lam - β₀) 1 := by
    have hfac : (lam - α₀) * (lam - β₀) =
        (lam ^ 2 + W'.a₁ * lam - W'.a₂) - (α₀ ^ 2 + W'.a₁ * α₀ - W'.a₂) := by
      simp [β₀]; ring
    have hprod1 : ValGe v Q ψ hψ ((lam - α₀) * (lam - β₀)) 1 := by
      rw [hfac]; exact valGe_sub hlam_quad (valGe_mono hα₀_eq (by omega))
    by_cases h1 : ValGe v Q ψ hψ (lam - α₀) 1
    · exact Or.inl h1
    · right
      refine ⟨isUnram_sub hlam_u hβ₀_ge.1, ?_⟩
      by_cases hb0 : lam - β₀ = 0
      · exact Or.inl hb0
      · right
        have ha0 : lam - α₀ ≠ 0 := fun h => h1 (by rw [h]; exact valGe_zero v Q ψ hψ 1)
        have ha_ge0 : ValGe v Q ψ hψ (lam - α₀) 0 := valGe_sub hlam_ge0 hα₀_ge
        have ha_v0 : uval v Q ψ hψ (lam - α₀) = 0 := by
          have hge0 := ha_ge0.2.resolve_left ha0
          have hlt1 : ¬ (1 ≤ uval v Q ψ hψ (lam - α₀)) := fun h => h1 ⟨ha_ge0.1, Or.inr h⟩
          omega
        have hge1 := hprod1.2.resolve_left (mul_ne_zero ha0 hb0)
        rw [uval_mul v Q ψ hψ ha_ge0.1 ha0 (isUnram_sub hlam_u hβ₀_ge.1) hb0, ha_v0, zero_add] at hge1
        exact hge1
  have hα₁_u : IsUnram Q α₁ := by
    have : α₁ = (α₁ - α₀) + α₀ := by ring
    rw [this]; exact isUnram_add hα₁_d.1 hα₀_u
  have hα₂_u : IsUnram Q α₂ := by
    have : α₂ = (α₂ - α₀) + α₀ := by ring
    rw [this]; exact isUnram_add hα₂_d.1 hα₀_u
  set u₁ := y₁' - x₁' * α₁
  set w₁ := y₁' - x₁' * (-W'.a₁ - α₁)
  set u₂ := y₂' - x₂' * α₂
  set w₂ := y₂' - x₂' * (-W'.a₁ - α₂)
  set u₂n := y₂n' - x₂' * α₂
  set w₂n := y₂n' - x₂' * (-W'.a₁ - α₂)
  have hu₁_u : IsUnram Q u₁ := isUnram_sub hy₁'.1 (isUnram_mul hx₁'.1 hα₁_u)
  have hw₁_u : IsUnram Q w₁ := isUnram_sub hy₁'.1 (isUnram_mul hx₁'.1 (isUnram_sub (isUnram_neg hW'a₁_ge.1) hα₁_u))
  have hu₂_u : IsUnram Q u₂ := isUnram_sub hy₂'.1 (isUnram_mul hx₂'.1 hα₂_u)
  have hw₂_u : IsUnram Q w₂ := isUnram_sub hy₂'.1 (isUnram_mul hx₂'.1 (isUnram_sub (isUnram_neg hW'a₁_ge.1) hα₂_u))
  have hu₂n_eq : u₂n = -w₂ - W'.a₃ := by dsimp only [u₂n, w₂]; rw [hy₂n'_eq]; ring
  have hw₂n_eq : w₂n = -u₂ - W'.a₃ := by dsimp only [w₂n, u₂]; rw [hy₂n'_eq]; ring
  have hu₂n_val : u₂n ≠ 0 ∧ uval v Q ψ hψ u₂n = ((n - k : ℕ) : ℤ) := by
    have h := uval_add_eq_of_lt (isUnram_neg hw₂_u) (neg_ne_zero.mpr hw₂_ne)
      (by rw [uval_neg v Q ψ hψ hw₂_u hw₂_ne, hw₂_v]; exact valGe_mono (valGe_neg hW'a₃_ge) (by omega))
    rw [← sub_eq_add_neg, ← hu₂n_eq] at h
    exact ⟨h.1, by rw [h.2, uval_neg v Q ψ hψ hw₂_u hw₂_ne, hw₂_v]⟩
  have hw₂n_val : w₂n ≠ 0 ∧ uval v Q ψ hψ w₂n = (k : ℤ) := by
    have h := uval_add_eq_of_lt (isUnram_neg hu₂_u) (neg_ne_zero.mpr hu₂_ne)
      (by rw [uval_neg v Q ψ hψ hu₂_u hu₂_ne, hu₂_v]; exact valGe_mono (valGe_neg hW'a₃_ge) (by omega))
    rw [← sub_eq_add_neg, ← hw₂n_eq] at h
    exact ⟨h.1, by rw [h.2, uval_neg v Q ψ hψ hu₂_u hu₂_ne, hu₂_v]⟩
  let m : ℕ := min k (n - k)
  have hm1 : 1 ≤ m := le_min hk1 (by omega)
  have hmn : (m : ℤ) ≤ n + 1 := by omega
  have hx₁'_gem : ValGe v Q ψ hψ x₁' m := by
    have hrel : (2 * α₁ + W'.a₁) * x₁' = w₁ - u₁ := by dsimp only [u₁, w₁]; ring
    have hfac_eq : 2 * α₁ + W'.a₁ = (α₀ - β₀) + 2 * (α₁ - α₀) := by simp [β₀]; ring
    have h2d : ValGe v Q ψ hψ (2 * (α₁ - α₀)) 1 := by
      simpa using valGe_mul (valGe_of_res (isUnram_natCast Q 2) (res_natCast hψ 2)) hα₁_d
    have hfac := uval_add_eq_of_lt (isUnram_sub hα₀_u hβ₀_ge.1) hαβ_unit.1 (by rw [hαβ_unit.2]; exact h2d)
    rw [← hfac_eq] at hfac
    have hwu : ValGe v Q ψ hψ (w₁ - u₁) m :=
      valGe_sub ⟨hw₁_u, Or.inr (by rw [hw₁_v]; omega)⟩ ⟨hu₁_u, Or.inr (by rw [hu₁_v]; omega)⟩
    rw [← hrel] at hwu
    refine ⟨hx₁'.1, ?_⟩
    by_cases h0 : x₁' = 0
    · exact Or.inl h0
    · right
      have hge := hwu.2.resolve_left (mul_ne_zero hfac.1 h0)
      rw [uval_mul v Q ψ hψ (by rw [hfac_eq]; exact isUnram_add (isUnram_sub hα₀_u hβ₀_ge.1) h2d.1)
        hfac.1 hx₁'.1 h0, hfac.2, hαβ_unit.2, zero_add] at hge
      exact hge
  have hx₂'_gem : ValGe v Q ψ hψ x₂' m := by
    have hrel : (2 * α₂ + W'.a₁) * x₂' = w₂ - u₂ := by dsimp only [u₂, w₂]; ring
    have hfac_eq : 2 * α₂ + W'.a₁ = (α₀ - β₀) + 2 * (α₂ - α₀) := by simp [β₀]; ring
    have h2d : ValGe v Q ψ hψ (2 * (α₂ - α₀)) 1 := by
      simpa using valGe_mul (valGe_of_res (isUnram_natCast Q 2) (res_natCast hψ 2)) hα₂_d
    have hfac := uval_add_eq_of_lt (isUnram_sub hα₀_u hβ₀_ge.1) hαβ_unit.1 (by rw [hαβ_unit.2]; exact h2d)
    rw [← hfac_eq] at hfac
    have hwu : ValGe v Q ψ hψ (w₂ - u₂) m :=
      valGe_sub ⟨hw₂_u, Or.inr (by rw [hw₂_v]; omega)⟩ ⟨hu₂_u, Or.inr (by rw [hu₂_v]; omega)⟩
    rw [← hrel] at hwu
    refine ⟨hx₂'.1, ?_⟩
    by_cases h0 : x₂' = 0
    · exact Or.inl h0
    · right
      have hge := hwu.2.resolve_left (mul_ne_zero hfac.1 h0)
      rw [uval_mul v Q ψ hψ (by rw [hfac_eq]; exact isUnram_add (isUnram_sub hα₀_u hβ₀_ge.1) h2d.1)
        hfac.1 hx₂'.1 h0, hfac.2, hαβ_unit.2, zero_add] at hge
      exact hge
  have hα₁_dm : ValGe v Q ψ hψ (α₁ - α₀) m := hα_dev (by omega) hmn hα₁_d hα₁_e hx₁'_gem
  have hα₂_dm : ValGe v Q ψ hψ (α₂ - α₀) m := hα_dev (by omega) hmn hα₂_d hα₂_e hx₂'_gem
  have hdx₁ : ValGe v Q ψ hψ (x₁' * (α₁ - α₀)) (m + m) := valGe_mul hx₁'_gem hα₁_dm
  have hdx₂ : ValGe v Q ψ hψ (x₂' * (α₂ - α₀)) (m + m) := valGe_mul hx₂'_gem hα₂_dm
  have hy₁'_gem : ValGe v Q ψ hψ y₁' m := by
    have : y₁' = u₁ + x₁' * (α₁ - α₀) + x₁' * α₀ := by dsimp [u₁]; ring
    rw [this]
    exact valGe_add (valGe_add ⟨hu₁_u, Or.inr (by rw [hu₁_v]; omega)⟩ (valGe_mono hdx₁ (by omega)))
      (by simpa using valGe_mul hx₁'_gem hα₀_ge)
  have hy₂'_gem : ValGe v Q ψ hψ y₂' m := by
    have : y₂' = u₂ + x₂' * (α₂ - α₀) + x₂' * α₀ := by dsimp [u₂]; ring
    rw [this]
    exact valGe_add (valGe_add ⟨hu₂_u, Or.inr (by rw [hu₂_v]; omega)⟩ (valGe_mono hdx₂ (by omega)))
      (by simpa using valGe_mul hx₂'_gem hα₀_ge)
  have hy₂n'_gem : ValGe v Q ψ hψ y₂n' m := by
    rw [hy₂n'_eq]
    exact valGe_sub (valGe_sub (valGe_neg hy₂'_gem) (by simpa using valGe_mul hW'a₁_ge hx₂'_gem))
      (valGe_mono hW'a₃_ge (by omega))
  have hslope1 : lam * (x₁' - x₂') = y₁' - y₂n' := by
    have h := slope_mul_sub_x (W.toAffine.baseChange Qbar) h₁.left
      ((Affine.nonsingular_neg ..).mpr h₂).left hxy_nneg
    change lam * (x₁ - x₂) = y₁ - y₂n at h
    have h1 : x₁' - x₂' = x₁ - x₂ := by simp [x₁', x₂']
    have h2 : y₁' - y₂n' = y₁ - y₂n := by simp [y₁', y₂n']
    rw [h1, h2]; exact h
  have hslope2 : lam * (y₁' + y₂n' + W'.a₁ * x₂' + W'.a₃) =
      x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'.a₂ * (x₁' + x₂') + W'.a₄ - W'.a₁ * y₁' := by
    have h := slope_mul_sum_y (W.toAffine.baseChange Qbar) h₁.left
      ((Affine.nonsingular_neg ..).mpr h₂).left hxy_nneg
    change lam * (y₁ + y₂n + WQ.a₁ * x₂ + WQ.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + WQ.a₂ * (x₁ + x₂) + WQ.a₄ - WQ.a₁ * y₁ at h
    have h1 : y₁' + y₂n' + W'.a₁ * x₂' + W'.a₃ = y₁ + y₂n + WQ.a₁ * x₂ + WQ.a₃ := by
      rw [hW'_def]; dsimp only [x₁', y₁', x₂', y₂n', WQ]; ring
    have h2 : x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'.a₂ * (x₁' + x₂') + W'.a₄ - W'.a₁ * y₁' =
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + WQ.a₂ * (x₁ + x₂) + WQ.a₄ - WQ.a₁ * y₁ := by
      rw [hW'_def]; dsimp only [x₁', y₁', x₂', WQ]; ring
    rw [h1, h2]; exact h
  have hcontra_root : ∀ (c₀ d₀ z₁ z₂ : Qbar) (k₁ k₂ : ℕ),
      c₀ + d₀ = -W'.a₁ →
      ValGe v Q ψ hψ c₀ 0 → ValGe v Q ψ hψ d₀ 0 →
      (d₀ - c₀ ≠ 0 ∧ uval v Q ψ hψ (d₀ - c₀) = 0) →
      ValGe v Q ψ hψ (c₀ ^ 2 + W'.a₁ * c₀ - W'.a₂) (n + 1) →
      ValGe v Q ψ hψ (lam - c₀) 1 →
      ValGe v Q ψ hψ ((y₁' - c₀ * x₁') - z₁) (m + m) →
      ValGe v Q ψ hψ ((y₂n' - c₀ * x₂') - z₂) (m + m) →
      (z₁ ≠ 0 ∧ uval v Q ψ hψ z₁ = (k₁ : ℤ)) →
      (z₂ ≠ 0 ∧ uval v Q ψ hψ z₂ = (k₂ : ℤ)) →
      k₁ + k₂ = n → min k₁ k₂ = m → False := by
    intro c₀ d₀ z₁ z₂ k₁ k₂ hcd hc₀ hd₀ hdc hc₀_eq hlamc hdiff1 hdiff2 hz₁_val hz₂_val hk12 hm_eq
    have hz₁_u : IsUnram Q z₁ := by
      have : z₁ = (y₁' - c₀ * x₁') - ((y₁' - c₀ * x₁') - z₁) := by ring
      rw [this]; exact isUnram_sub (isUnram_sub hy₁'.1 (isUnram_mul hc₀.1 hx₁'.1)) hdiff1.1
    have hz₂_u : IsUnram Q z₂ := by
      have : z₂ = (y₂n' - c₀ * x₂') - ((y₂n' - c₀ * x₂') - z₂) := by ring
      rw [this]; exact isUnram_sub (isUnram_sub hy₂n'_gem.1 (isUnram_mul hc₀.1 hx₂'.1)) hdiff2.1
    have hs1 : (lam - c₀) * (x₁' - x₂') = (y₁' - c₀ * x₁') - (y₂n' - c₀ * x₂') := by
      linear_combination hslope1
    have hs1_ge : ValGe v Q ψ hψ ((y₁' - c₀ * x₁') - (y₂n' - c₀ * x₂')) (1 + m) := by
      rw [← hs1]; exact valGe_mul hlamc (valGe_sub hx₁'_gem hx₂'_gem)
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have hk1m : k₁ = m := by omega
      have hy1_v : (y₁' - c₀ * x₁') ≠ 0 ∧ uval v Q ψ hψ (y₁' - c₀ * x₁') = (m : ℤ) := by
        have : y₁' - c₀ * x₁' = z₁ + ((y₁' - c₀ * x₁') - z₁) := by ring
        rw [this]
        have h := uval_add_eq_of_lt hz₁_u hz₁_val.1 (by rw [hz₁_val.2]; exact valGe_mono hdiff1 (by omega))
        exact ⟨h.1, by rw [h.2, hz₁_val.2, hk1m]⟩
      have hy2_ge : ValGe v Q ψ hψ (y₂n' - c₀ * x₂') (m + 1) := by
        have : y₂n' - c₀ * x₂' = z₂ + ((y₂n' - c₀ * x₂') - z₂) := by ring
        rw [this]
        exact valGe_add ⟨hz₂_u, Or.inr (by rw [hz₂_val.2]; omega)⟩ (valGe_mono hdiff2 (by omega))
      have htot := uval_add_eq_of_lt (isUnram_sub hy₁'.1 (isUnram_mul hc₀.1 hx₁'.1)) hy1_v.1
        (by rw [hy1_v.2]; exact valGe_neg hy2_ge)
      rw [← sub_eq_add_neg] at htot
      have hge := hs1_ge.2.resolve_left htot.1
      rw [htot.2, hy1_v.2] at hge
      omega
    · have hk1m : k₁ = m := by omega
      have hy1_v : (y₁' - c₀ * x₁') ≠ 0 ∧ uval v Q ψ hψ (y₁' - c₀ * x₁') = (m : ℤ) := by
        have : y₁' - c₀ * x₁' = z₁ + ((y₁' - c₀ * x₁') - z₁) := by ring
        rw [this]
        have h := uval_add_eq_of_lt hz₁_u hz₁_val.1 (by rw [hz₁_val.2]; exact valGe_mono hdiff1 (by omega))
        exact ⟨h.1, by rw [h.2, hz₁_val.2, hk1m]⟩
      let ε := c₀ ^ 2 + W'.a₁ * c₀ - W'.a₂
      let d := (y₁' - c₀ * x₁') - (y₂n' - c₀ * x₂')
      have hs2 : (lam - c₀) * (y₁' + y₂n' + W'.a₁ * x₂' + W'.a₃) =
          (d₀ - c₀) * (y₁' - c₀ * x₁') +
          (c₀ * d + x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'.a₄ - c₀ * W'.a₃ - ε * (x₁' + x₂')) := by
        dsimp only [d, ε]
        have h1 : W'.a₁ = -(c₀ + d₀) := by linear_combination hcd
        linear_combination hslope2 - (y₁' - c₀ * x₁') * h1
      have hLHS_ge : ValGe v Q ψ hψ ((lam - c₀) * (y₁' + y₂n' + W'.a₁ * x₂' + W'.a₃)) (1 + m) := by
        refine valGe_mul hlamc ?_
        exact valGe_add (valGe_add (valGe_add hy₁'_gem hy₂n'_gem)
          (by simpa using valGe_mul hW'a₁_ge hx₂'_gem)) (valGe_mono hW'a₃_ge (by omega))
      have hmain_u : IsUnram Q ((d₀ - c₀) * (y₁' - c₀ * x₁')) :=
        isUnram_mul (isUnram_sub hd₀.1 hc₀.1) (isUnram_sub hy₁'.1 (isUnram_mul hc₀.1 hx₁'.1))
      have hmain_ne : (d₀ - c₀) * (y₁' - c₀ * x₁') ≠ 0 := mul_ne_zero hdc.1 hy1_v.1
      have hmain_v : uval v Q ψ hψ ((d₀ - c₀) * (y₁' - c₀ * x₁')) = (m : ℤ) := by
        rw [uval_mul v Q ψ hψ (isUnram_sub hd₀.1 hc₀.1) hdc.1
          (isUnram_sub hy₁'.1 (isUnram_mul hc₀.1 hx₁'.1)) hy1_v.1, hdc.2, hy1_v.2, zero_add]
      have herr2 : ValGe v Q ψ hψ
          (c₀ * d + x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'.a₄ - c₀ * W'.a₃ - ε * (x₁' + x₂')) (m + 1) := by
        have ht1 : ValGe v Q ψ hψ (c₀ * d) (m + 1) := valGe_mono (valGe_mul hc₀ hs1_ge) (by omega)
        have ht2 : ValGe v Q ψ hψ (x₁' ^ 2) (m + 1) := valGe_mono (valGe_pow hx₁'_gem 2) (by omega)
        have ht3 : ValGe v Q ψ hψ (x₁' * x₂') (m + 1) := valGe_mono (valGe_mul hx₁'_gem hx₂'_gem) (by omega)
        have ht4 : ValGe v Q ψ hψ (x₂' ^ 2) (m + 1) := valGe_mono (valGe_pow hx₂'_gem 2) (by omega)
        have ht5 : ValGe v Q ψ hψ W'.a₄ (m + 1) := valGe_mono hW'a₄_ge (by omega)
        have ht6 : ValGe v Q ψ hψ (c₀ * W'.a₃) (m + 1) := valGe_mono (valGe_mul hc₀ hW'a₃_ge) (by omega)
        have ht7 : ValGe v Q ψ hψ (ε * (x₁' + x₂')) (m + 1) :=
          valGe_mono (valGe_mul hc₀_eq (valGe_add hx₁'_gem hx₂'_gem)) (by omega)
        exact valGe_sub (valGe_sub (valGe_add (valGe_add (valGe_add (valGe_add ht1 ht2) ht3) ht4) ht5) ht6) ht7
      have htot := uval_add_eq_of_lt hmain_u hmain_ne (by rw [hmain_v]; exact herr2)
      rw [← hs2] at htot
      have hge := hLHS_ge.2.resolve_left htot.1
      rw [htot.2, hmain_v] at hge
      omega
    · have hk2m : k₂ = m := by omega
      have hy2_v : (y₂n' - c₀ * x₂') ≠ 0 ∧ uval v Q ψ hψ (y₂n' - c₀ * x₂') = (m : ℤ) := by
        have : y₂n' - c₀ * x₂' = z₂ + ((y₂n' - c₀ * x₂') - z₂) := by ring
        rw [this]
        have h := uval_add_eq_of_lt hz₂_u hz₂_val.1 (by rw [hz₂_val.2]; exact valGe_mono hdiff2 (by omega))
        exact ⟨h.1, by rw [h.2, hz₂_val.2, hk2m]⟩
      have hy1_ge : ValGe v Q ψ hψ (y₁' - c₀ * x₁') (m + 1) := by
        have : y₁' - c₀ * x₁' = z₁ + ((y₁' - c₀ * x₁') - z₁) := by ring
        rw [this]
        exact valGe_add ⟨hz₁_u, Or.inr (by rw [hz₁_val.2]; omega)⟩ (valGe_mono hdiff1 (by omega))
      have hy2n_u' : IsUnram Q (y₂n' - c₀ * x₂') := isUnram_sub hy₂n'_gem.1 (isUnram_mul hc₀.1 hx₂'.1)
      have htot := uval_add_eq_of_lt (isUnram_neg hy2n_u') (neg_ne_zero.mpr hy2_v.1)
        (by rw [uval_neg v Q ψ hψ hy2n_u' hy2_v.1, hy2_v.2]; exact hy1_ge)
      have hcomm : -(y₂n' - c₀ * x₂') + (y₁' - c₀ * x₁') = (y₁' - c₀ * x₁') - (y₂n' - c₀ * x₂') := by ring
      rw [hcomm] at htot
      have hge := hs1_ge.2.resolve_left htot.1
      rw [htot.2, uval_neg v Q ψ hψ hy2n_u' hy2_v.1, hy2_v.2] at hge
      omega
  rcases hlam_split with hlamα | hlamβ
  · exact hcontra_root α₀ β₀ u₁ u₂n k (n - k) (by simp [β₀]) hα₀_ge hβ₀_ge hβα_unit hα₀_eq hlamα
      (by have : (y₁' - α₀ * x₁') - u₁ = x₁' * (α₁ - α₀) := by dsimp [u₁]; ring
          rw [this]; exact hdx₁)
      (by have : (y₂n' - α₀ * x₂') - u₂n = x₂' * (α₂ - α₀) := by dsimp [u₂n]; ring
          rw [this]; exact hdx₂)
      ⟨hu₁_ne, hu₁_v⟩ hu₂n_val (by omega) rfl
  · have hβ₀_eq : ValGe v Q ψ hψ (β₀ ^ 2 + W'.a₁ * β₀ - W'.a₂) (n + 1) := by
      have : β₀ ^ 2 + W'.a₁ * β₀ - W'.a₂ = α₀ ^ 2 + W'.a₁ * α₀ - W'.a₂ := by simp [β₀]; ring
      rw [this]; exact hα₀_eq
    exact hcontra_root β₀ α₀ w₁ w₂n (n - k) k (by simp [β₀]) hβ₀_ge hα₀_ge hαβ_unit hβ₀_eq hlamβ
      (by have : (y₁' - β₀ * x₁') - w₁ = -(x₁' * (α₁ - α₀)) := by dsimp [w₁, β₀]; ring
          rw [this]; exact valGe_neg hdx₁)
      (by have : (y₂n' - β₀ * x₂') - w₂n = -(x₂' * (α₂ - α₀)) := by dsimp [w₂n, β₀]; ring
          rw [this]; exact valGe_neg hdx₂)
      ⟨hw₁_ne, hw₁_v⟩ hw₂n_val (by omega) (min_comm (n - k) k)

private lemma mult_comp_main
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (E : WeierstrassCurve ℚ) (_hE : E.IsElliptic)
    (hg : ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ))
    (hc : (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
      (v.adicCompletionIntegers ℚ)).c₄ ≠ 0)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic)
    (c1 : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₁ = a ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        b * (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
          (v.adicCompletionIntegers ℚ)).a₁)
    (c2 : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₂ = a ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        b * (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
          (v.adicCompletionIntegers ℚ)).a₂)
    (c3 : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₃ = a ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        b * (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
          (v.adicCompletionIntegers ℚ)).a₃)
    (c4 : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₄ = a ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        b * (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
          (v.adicCompletionIntegers ℚ)).a₄)
    (c6 : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₆ = a ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        b * (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
          (v.adicCompletionIntegers ℚ)).a₆) :
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let fix := fun P : (W.toAffine.baseChange Qbar).Point =>
      ∀ τ : Qbar ≃ₐ[ℚ] Qbar, InInertia Q τ → Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P
    let good := fun P : (W.toAffine.baseChange Qbar).Point =>
      ∀ x y h u w, P = Affine.Point.some x y h → resRel Q ψ x u → resRel Q ψ y w →
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w
    ∃ L : List (W.toAffine.baseChange Qbar).Point, (∀ T ∈ L, fix T) ∧
      ∀ P, fix P → ∃ T ∈ L, good (P - T) := by
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let kbar := AlgebraicClosure k
  let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
  let DK : WeierstrassCurve kbar := D.baseChange kbar
  let WQ : WeierstrassCurve Qbar := W.baseChange Qbar
  let fix := fun P : (W.toAffine.baseChange Qbar).Point =>
    ∀ τ : Qbar ≃ₐ[ℚ] Qbar, InInertia Q τ → Affine.Point.map (W' := W.toAffine) τ.toAlgHom P = P
  let good := fun P : (W.toAffine.baseChange Qbar).Point =>
    ∀ x y h u w, P = Affine.Point.some x y h → resRel Q ψ x u → resRel Q ψ y w →
      (D.toAffine.baseChange kbar).Nonsingular u w
  -- If every inertia-fixed point is already good, L = [0] suffices!
  by_cases hall : ∀ P, fix P → good P
  · refine ⟨[0], ?_, ?_⟩
    · intro T hT
      simp only [List.mem_singleton] at hT
      subst hT
      intro τ _; exact map_zero _
    · intro P hP
      refine ⟨0, List.mem_singleton_self 0, ?_⟩
      simpa only [sub_zero] using hall P hP
  push Not at hall
  obtain ⟨P₀, hP₀_fix, hP₀_ng⟩ := hall
  -- Extract the singular point (u₀, w₀) of DK from P₀
  dsimp only [good] at hP₀_ng
  push Not at hP₀_ng
  obtain ⟨xP₀, yP₀, hP₀_ns, u₀, w₀, hP₀_eq, hxP₀_res, hyP₀_res, hsing₀⟩ := hP₀_ng
  -- Coefficient residues
  have ha₁_res : resRel Q ψ WQ.a₁ DK.a₁ := res_of_cres v Q ψ hψ c1
  have ha₂_res : resRel Q ψ WQ.a₂ DK.a₂ := res_of_cres v Q ψ hψ c2
  have ha₃_res : resRel Q ψ WQ.a₃ DK.a₃ := res_of_cres v Q ψ hψ c3
  have ha₄_res : resRel Q ψ WQ.a₄ DK.a₄ := res_of_cres v Q ψ hψ c4
  have ha₆_res : resRel Q ψ WQ.a₆ DK.a₆ := res_of_cres v Q ψ hψ c6
  have ha₁_ge : ValGe v Q ψ hψ WQ.a₁ 0 := valGe_of_res (isUnram_algebraMap Q W.a₁) ha₁_res
  have ha₂_ge : ValGe v Q ψ hψ WQ.a₂ 0 := valGe_of_res (isUnram_algebraMap Q W.a₂) ha₂_res
  have ha₃_ge : ValGe v Q ψ hψ WQ.a₃ 0 := valGe_of_res (isUnram_algebraMap Q W.a₃) ha₃_res
  have ha₄_ge : ValGe v Q ψ hψ WQ.a₄ 0 := valGe_of_res (isUnram_algebraMap Q W.a₄) ha₄_res
  have ha₆_ge : ValGe v Q ψ hψ WQ.a₆ 0 := valGe_of_res (isUnram_algebraMap Q W.a₆) ha₆_res
  -- (u₀, w₀) satisfies DK.toAffine.Equation
  have h0_eq : DK.toAffine.Equation u₀ w₀ := by
    rw [Affine.equation_iff]
    have hP₀_weq := hP₀_ns.left
    rw [Affine.equation_iff] at hP₀_weq
    have hL := res_add hψ (res_add hψ (res_pow hψ hyP₀_res 2)
      (res_mul hψ (res_mul hψ ha₁_res hxP₀_res) hyP₀_res)) (res_mul hψ ha₃_res hyP₀_res)
    have hR := res_add hψ (res_add hψ (res_add hψ (res_pow hψ hxP₀_res 3)
      (res_mul hψ ha₂_res (res_pow hψ hxP₀_res 2))) (res_mul hψ ha₄_res hxP₀_res)) ha₆_res
    change resRel Q ψ (yP₀ ^ 2 + WQ.a₁ * xP₀ * yP₀ + WQ.a₃ * yP₀) _ at hL
    change resRel Q ψ (xP₀ ^ 3 + WQ.a₂ * xP₀ ^ 2 + WQ.a₄ * xP₀ + WQ.a₆) _ at hR
    rw [hP₀_weq] at hL
    exact res_unique hψ hL hR
  -- D.Δ = 0 and DK.c₄ ≠ 0, so WQ.Δ has positive valuation n ≥ 1
  have hD_Δ : D.Δ = 0 := by
    rw [WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction, WeierstrassCurve.isElliptic_iff] at hg
    by_contra hne
    exact hg (isUnit_iff_ne_zero.mpr hne)
  have hDK_Δ : DK.Δ = 0 := by
    rw [show DK.Δ = algebraMap k kbar D.Δ from WeierstrassCurve.map_Δ D (algebraMap k kbar), hD_Δ, map_zero]
  have hDK_c₄ : DK.c₄ ≠ 0 := by
    rw [show DK.c₄ = algebraMap k kbar D.c₄ from WeierstrassCurve.map_c₄ D (algebraMap k kbar)]
    exact (map_ne_zero (algebraMap k kbar)).mpr hc
  have hWΔ_ne : WQ.Δ ≠ 0 := by
    have : W.IsElliptic := hW
    rw [show WQ.Δ = algebraMap ℚ Qbar W.Δ from WeierstrassCurve.map_Δ W (algebraMap ℚ Qbar)]
    exact (map_ne_zero (algebraMap ℚ Qbar)).mpr (isUnit_iff_ne_zero.mp W.isUnit_Δ)
  have hWΔ_res : resRel Q ψ WQ.Δ 0 := by
    rw [← hDK_Δ]
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have h2 : resRel Q ψ (2 : Qbar) (2 : kbar) := by simpa only [Nat.cast_ofNat] using res_natCast hψ 2
    have h4 : resRel Q ψ (4 : Qbar) (4 : kbar) := by simpa only [Nat.cast_ofNat] using res_natCast hψ 4
    have h8 : resRel Q ψ (8 : Qbar) (8 : kbar) := by simpa only [Nat.cast_ofNat] using res_natCast hψ 8
    have h9 : resRel Q ψ (9 : Qbar) (9 : kbar) := by simpa only [Nat.cast_ofNat] using res_natCast hψ 9
    have h27 : resRel Q ψ (27 : Qbar) (27 : kbar) := by simpa only [Nat.cast_ofNat] using res_natCast hψ 27
    have hb₂ := res_add hψ (res_pow hψ ha₁_res 2) (res_mul hψ h4 ha₂_res)
    have hb₄ := res_add hψ (res_mul hψ h2 ha₄_res) (res_mul hψ ha₁_res ha₃_res)
    have hb₆ := res_add hψ (res_pow hψ ha₃_res 2) (res_mul hψ h4 ha₆_res)
    have hb₈ := res_sub hψ (res_add hψ (res_sub hψ (res_add hψ
      (res_mul hψ (res_pow hψ ha₁_res 2) ha₆_res)
      (res_mul hψ (res_mul hψ h4 ha₂_res) ha₆_res))
      (res_mul hψ (res_mul hψ ha₁_res ha₃_res) ha₄_res))
      (res_mul hψ ha₂_res (res_pow hψ ha₃_res 2))) (res_pow hψ ha₄_res 2)
    exact res_add hψ (res_sub hψ (res_sub hψ
      (res_mul hψ (res_neg (res_pow hψ hb₂ 2)) hb₈)
      (res_mul hψ h8 (res_pow hψ hb₄ 3)))
      (res_mul hψ h27 (res_pow hψ hb₆ 2)))
      (res_mul hψ (res_mul hψ (res_mul hψ h9 hb₂) hb₄) hb₆)
  have hWΔ_u : IsUnram Q WQ.Δ := by
    rw [show WQ.Δ = algebraMap ℚ Qbar W.Δ from WeierstrassCurve.map_Δ W (algebraMap ℚ Qbar)]
    exact isUnram_algebraMap Q W.Δ
  have hWΔ_pos : 1 ≤ uval v Q ψ hψ WQ.Δ :=
    ((valGe_one_iff_res_zero v Q ψ hψ hWΔ_u).mpr hWΔ_res).2.resolve_left hWΔ_ne
  let n : ℕ := (uval v Q ψ hψ WQ.Δ).toNat
  have hn_eq : (n : ℤ) = uval v Q ψ hψ WQ.Δ := Int.toNat_of_nonneg (by omega)
  have hn_pos : 1 ≤ n := by omega
  -- Lift (u₀, w₀) to Teichmuller (r₀, s₀) in Obar^{I_Q}, then Hensel-lift mod p^{n+1}
  obtain ⟨r₀O, hr₀_ψ, hr₀_u⟩ := exists_unram_lift v Q ψ hψ u₀
  obtain ⟨s₀O, hs₀_ψ, hs₀_u⟩ := exists_unram_lift v Q ψ hψ w₀
  let r₀ : Qbar := r₀O.val
  let s₀ : Qbar := s₀O.val
  have hr₀_res : resRel Q ψ r₀ u₀ := hr₀_ψ ▸ res_of_obar hψ r₀O
  have hs₀_res : resRel Q ψ s₀ w₀ := hs₀_ψ ▸ res_of_obar hψ s₀O
  have hr₀_ge : ValGe v Q ψ hψ r₀ 0 := valGe_of_res hr₀_u hr₀_res
  have hs₀_ge : ValGe v Q ψ hψ s₀ 0 := valGe_of_res hs₀_u hs₀_res
  -- Check that F_x(r₀, s₀) and F_y(r₀, s₀) have residue 0, and b₂' = a₁^2 + 4 a₂ + 12 r₀ is a unit!
  have h0_der : DK.a₁ * w₀ - (3 * u₀ ^ 2 + 2 * DK.a₂ * u₀ + DK.a₄) = 0 ∧ 2 * w₀ + DK.a₁ * u₀ + DK.a₃ = 0 := by
    rw [Affine.nonsingular_iff', not_and_or] at hsing₀
    rcases hsing₀ with hne | hd
    · exact (hne h0_eq).elim
    · push Not at hd; exact hd
  have hFx0 : ValGe v Q ψ hψ (WQ.a₁ * s₀ - (3 * r₀ ^ 2 + 2 * WQ.a₂ * r₀ + WQ.a₄)) 1 := by
    have hFx0_u : IsUnram Q (WQ.a₁ * s₀ - (3 * r₀ ^ 2 + 2 * WQ.a₂ * r₀ + WQ.a₄)) := by
      simpa only [Nat.cast_ofNat] using
        (isUnram_sub (isUnram_mul ha₁_ge.1 hs₀_u)
          (isUnram_add (isUnram_add (isUnram_mul (isUnram_natCast Q 3) (isUnram_pow hr₀_u 2))
            (isUnram_mul (isUnram_mul (isUnram_natCast Q 2) ha₂_ge.1) hr₀_u)) ha₄_ge.1))
    rw [valGe_one_iff_res_zero v Q ψ hψ hFx0_u]
    rw [← h0_der.1]
    exact res_sub hψ (res_mul hψ ha₁_res hs₀_res)
      (res_add hψ (res_add hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 3) (res_pow hψ hr₀_res 2))
        (res_mul hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) ha₂_res) hr₀_res)) ha₄_res)
  have hFy0 : ValGe v Q ψ hψ (2 * s₀ + WQ.a₁ * r₀ + WQ.a₃) 1 := by
    have hFy0_u : IsUnram Q (2 * s₀ + WQ.a₁ * r₀ + WQ.a₃) := by
      simpa only [Nat.cast_ofNat] using
        (isUnram_add (isUnram_add (isUnram_mul (isUnram_natCast Q 2) hs₀_u) (isUnram_mul ha₁_ge.1 hr₀_u)) ha₃_ge.1)
    rw [valGe_one_iff_res_zero v Q ψ hψ hFy0_u]
    rw [← h0_der.2]
    exact res_add hψ (res_add hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) hs₀_res)
      (res_mul hψ ha₁_res hr₀_res)) ha₃_res
  -- Show DK.a₁^2 + 4*DK.a₂ + 12*u₀ ≠ 0 because its square equals DK.c₄ ≠ 0!
  have hb₂_DK_ne : DK.a₁ ^ 2 + 4 * DK.a₂ + 12 * u₀ ≠ 0 := by
    intro h0
    apply hDK_c₄
    have h1 := h0_der.1
    have h2 := h0_der.2
    have hsq : (DK.a₁ ^ 2 + 4 * DK.a₂ + 12 * u₀) ^ 2 =
        DK.c₄ + 24 * (2 * (DK.a₄ - DK.a₁ * w₀ + 2 * DK.a₂ * u₀ + 3 * u₀ ^ 2) +
          DK.a₁ * (DK.a₃ + DK.a₁ * u₀ + 2 * w₀)) := by
      dsimp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have h3 : DK.a₄ - DK.a₁ * w₀ + 2 * DK.a₂ * u₀ + 3 * u₀ ^ 2 = 0 := by linear_combination -h1
    have h4 : DK.a₃ + DK.a₁ * u₀ + 2 * w₀ = 0 := by linear_combination h2
    rw [h0, h3, h4] at hsq
    linear_combination -hsq
  have hb₂_res : resRel Q ψ (WQ.a₁ ^ 2 + 4 * WQ.a₂ + 12 * r₀) (DK.a₁ ^ 2 + 4 * DK.a₂ + 12 * u₀) :=
    res_add hψ (res_add hψ (res_pow hψ ha₁_res 2) (res_mul hψ (res_natCast hψ 4) ha₂_res))
      (res_mul hψ (res_natCast hψ 12) hr₀_res)
  have hb₂_unit := uval_eq_zero_of_res_ne_zero v Q ψ hψ
    (isUnram_add (isUnram_add (isUnram_pow ha₁_ge.1 2)
      (isUnram_mul (isUnram_natCast Q 4) ha₂_ge.1)) (isUnram_mul (isUnram_natCast Q 12) hr₀_u))
    hb₂_res hb₂_DK_ne
  -- Perform (n+1)-step 2-variable Hensel lift of the node!
  obtain ⟨r, s, hrr, hss, hFx_n, hFy_n⟩ :=
    hensel_node_shift v Q ψ hψ WQ.a₁ WQ.a₂ WQ.a₃ WQ.a₄ ha₁_ge ha₂_ge ha₃_ge ha₄_ge
      r₀ s₀ hr₀_ge hs₀_ge hFx0 hFy0 hb₂_unit n
  have hr_res : resRel Q ψ r u₀ := by
    have hdiff0 : resRel Q ψ (r - r₀) 0 := (valGe_one_iff_res_zero v Q ψ hψ hrr.1).mp hrr
    have := res_add hψ hdiff0 hr₀_res
    simpa using this
  have hs_res : resRel Q ψ s w₀ := by
    have hdiff0 : resRel Q ψ (s - s₀) 0 := (valGe_one_iff_res_zero v Q ψ hψ hss.1).mp hss
    have := res_add hψ hdiff0 hs₀_res
    simpa using this
  have hr_u : IsUnram Q r := by
    have : r = (r - r₀) + r₀ := by ring
    rw [this]; exact isUnram_add hrr.1 hr₀_u
  have hs_u : IsUnram Q s := by
    have : s = (s - s₀) + s₀ := by ring
    rw [this]; exact isUnram_add hss.1 hs₀_u
  have hr_ge : ValGe v Q ψ hψ r 0 := valGe_of_res hr_u hr_res
  have hs_ge : ValGe v Q ψ hψ s 0 := valGe_of_res hs_u hs_res
  -- Shifted curve W' = translate(W, r, s)
  let W' : WeierstrassCurve Qbar :=
    ⟨WQ.a₁, WQ.a₂ + 3 * r, WQ.a₃ + WQ.a₁ * r + 2 * s,
     WQ.a₄ - WQ.a₁ * s + 2 * WQ.a₂ * r + 3 * r ^ 2,
     WQ.a₆ + WQ.a₄ * r + WQ.a₂ * r ^ 2 + r ^ 3 - s ^ 2 - WQ.a₁ * r * s - WQ.a₃ * s⟩
  have hW'a₁_ge : ValGe v Q ψ hψ W'.a₁ 0 := ha₁_ge
  have hW'a₂_ge : ValGe v Q ψ hψ W'.a₂ 0 :=
    valGe_add ha₂_ge (by simpa using valGe_mul (valGe_of_res (isUnram_natCast Q 3) (res_natCast hψ 3)) hr_ge)
  have hW'a₃_ge : ValGe v Q ψ hψ W'.a₃ (n + 1) := by
    have : W'.a₃ = 2 * s + WQ.a₁ * r + WQ.a₃ := by dsimp [W']; ring
    rw [this]; exact hFy_n
  have hW'a₄_ge : ValGe v Q ψ hψ W'.a₄ (n + 1) := by
    have : W'.a₄ = -(WQ.a₁ * s - (3 * r ^ 2 + 2 * WQ.a₂ * r + WQ.a₄)) := by dsimp [W']; ring
    rw [this]; exact valGe_neg hFx_n
  have hW'a₆_u : IsUnram Q W'.a₆ := by
    dsimp [W']
    exact isUnram_sub (isUnram_sub (isUnram_sub (isUnram_add (isUnram_add (isUnram_add ha₆_ge.1
      (isUnram_mul ha₄_ge.1 hr_u)) (isUnram_mul ha₂_ge.1 (isUnram_pow hr_u 2)))
      (isUnram_pow hr_u 3)) (isUnram_pow hs_u 2))
      (isUnram_mul (isUnram_mul ha₁_ge.1 hr_u) hs_u)) (isUnram_mul ha₃_ge.1 hs_u)
  have hW'b₂_res : resRel Q ψ W'.b₂ (DK.a₁ ^ 2 + 4 * DK.a₂ + 12 * u₀) := by
    rw [show W'.b₂ = WQ.a₁ ^ 2 + 4 * WQ.a₂ + 12 * r from shifted_b₂_eq WQ r s]
    exact res_add hψ (res_add hψ (res_pow hψ ha₁_res 2) (res_mul hψ (res_natCast hψ 4) ha₂_res))
      (res_mul hψ (res_natCast hψ 12) hr_res)
  have hW'b₂_u : IsUnram Q W'.b₂ := by
    rw [show W'.b₂ = WQ.a₁ ^ 2 + 4 * WQ.a₂ + 12 * r from shifted_b₂_eq WQ r s]
    exact isUnram_add (isUnram_add (isUnram_pow ha₁_ge.1 2)
      (isUnram_mul (isUnram_natCast Q 4) ha₂_ge.1)) (isUnram_mul (isUnram_natCast Q 12) hr_u)
  have hW'b₂_unit := uval_eq_zero_of_res_ne_zero v Q ψ hψ hW'b₂_u hW'b₂_res hb₂_DK_ne
  -- Compute uval(W'.a₆) = n from W'.Δ = WQ.Δ = -b₂^3 * a₆ + (terms of val ≥ 2n+2)
  have hW'a₆_val : W'.a₆ ≠ 0 ∧ uval v Q ψ hψ W'.a₆ = (n : ℤ) := by
    have hΔ_eq : W'.Δ = -W'.b₂ ^ 3 * W'.a₆ +
        (W'.b₂ ^ 2 * (W'.a₁ * W'.a₃ * W'.a₄ - W'.a₂ * W'.a₃ ^ 2 + W'.a₄ ^ 2) -
         8 * W'.b₄ ^ 3 - 27 * W'.b₆ ^ 2 + 9 * W'.b₂ * W'.b₄ * W'.b₆) := by
      dsimp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    -- Wait: b₆ = a₃^2 + 4 a₆ contains 4 a₆! So isolate a₆ carefully:
    -- -b₂^3 a₆ - 27 (4 a₆)^2 + 9 b₂ b₄ (4 a₆) = a₆ * (-b₂^3 - 432 a₆ + 36 b₂ b₄ - 216 a₃^2) + ...
    have hW'a₆_res0 : resRel Q ψ W'.a₆ 0 := by
      -- Since (u₀, w₀) is on DK, W'.a₆ reduces to F_DK(u₀, w₀) = 0
      have h0_sub : DK.a₆ + DK.a₄ * u₀ + DK.a₂ * u₀ ^ 2 + u₀ ^ 3 - w₀ ^ 2 -
          DK.a₁ * u₀ * w₀ - DK.a₃ * w₀ = 0 := by
        rw [Affine.equation_iff] at h0_eq; linear_combination -h0_eq
      rw [← h0_sub]
      dsimp [W']
      exact res_sub hψ (res_sub hψ (res_sub hψ (res_add hψ (res_add hψ (res_add hψ ha₆_res
        (res_mul hψ ha₄_res hr_res)) (res_mul hψ ha₂_res (res_pow hψ hr_res 2)))
        (res_pow hψ hr_res 3)) (res_pow hψ hs_res 2))
        (res_mul hψ (res_mul hψ ha₁_res hr_res) hs_res)) (res_mul hψ ha₃_res hs_res)
    have hW'a₆_ge1 : ValGe v Q ψ hψ W'.a₆ 1 := (valGe_one_iff_res_zero v Q ψ hψ hW'a₆_u).mpr hW'a₆_res0
    -- Write W'.Δ = W'.a₆ * U + R_err where U = -b₂^3 - 432 a₆ + 36 b₂ b₄ - 216 a₃^2 (unit!) and R_err has val ≥ 2n+2
    let U : Qbar := -W'.b₂ ^ 3 - 432 * W'.a₆ + 36 * W'.b₂ * W'.b₄ - 216 * W'.a₃ ^ 2
    let R_err : Qbar := W'.b₂ ^ 2 * (W'.a₁ * W'.a₃ * W'.a₄ - W'.a₂ * W'.a₃ ^ 2 + W'.a₄ ^ 2) -
      8 * W'.b₄ ^ 3 - 27 * W'.a₃ ^ 4 + 9 * W'.b₂ * W'.b₄ * W'.a₃ ^ 2
    have hΔ_split : WQ.Δ = W'.a₆ * U + R_err := by
      rw [← shifted_Δ_eq WQ r s]
      dsimp only [U, R_err, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hW'b₄_ge : ValGe v Q ψ hψ W'.b₄ (n + 1) := by
      dsimp only [WeierstrassCurve.b₄]
      have h2 : ValGe v Q ψ hψ (2 : Qbar) 0 := valGe_of_res (isUnram_natCast Q 2) (res_natCast hψ 2)
      exact valGe_add (by simpa using valGe_mul h2 hW'a₄_ge) (by simpa using valGe_mul hW'a₁_ge hW'a₃_ge)
    have hW'b₂_ge0 : ValGe v Q ψ hψ W'.b₂ 0 := ⟨hW'b₂_u, Or.inr (by omega)⟩
    have hU_res : resRel Q ψ U (-(DK.a₁ ^ 2 + 4 * DK.a₂ + 12 * u₀) ^ 3) := by
      have hb₄_0 : resRel Q ψ W'.b₄ 0 :=
        (valGe_one_iff_res_zero v Q ψ hψ hW'b₄_ge.1).mp (valGe_mono hW'b₄_ge (by omega))
      have ha₃_0 : resRel Q ψ W'.a₃ 0 :=
        (valGe_one_iff_res_zero v Q ψ hψ hW'a₃_ge.1).mp (valGe_mono hW'a₃_ge (by omega))
      have h1 := res_neg (res_pow hψ hW'b₂_res 3)
      have h2 := res_mul hψ (res_natCast hψ 432) hW'a₆_res0
      have h3 := res_mul hψ (res_mul hψ (res_natCast hψ 36) hW'b₂_res) hb₄_0
      have h4 := res_mul hψ (res_natCast hψ 216) (res_pow hψ ha₃_0 2)
      have := res_sub hψ (res_add hψ (res_sub hψ h1 h2) h3) h4
      simpa only [U, Nat.cast_ofNat, mul_zero, sub_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] using this
    have hU_u : IsUnram Q U :=
      isUnram_sub (isUnram_add (isUnram_sub (isUnram_neg (isUnram_pow hW'b₂_u 3))
        (isUnram_mul (isUnram_natCast Q 432) hW'a₆_u))
        (isUnram_mul (isUnram_mul (isUnram_natCast Q 36) hW'b₂_u) hW'b₄_ge.1))
        (isUnram_mul (isUnram_natCast Q 216) (isUnram_pow hW'a₃_ge.1 2))
    have hU_unit := uval_eq_zero_of_res_ne_zero v Q ψ hψ hU_u hU_res
      (neg_ne_zero.mpr (pow_ne_zero 3 hb₂_DK_ne))
    have hR_ge : ValGe v Q ψ hψ R_err (n + 1) := by
      have h1 : ValGe v Q ψ hψ (W'.a₁ * W'.a₃ * W'.a₄) (n + 1) :=
        valGe_mono (valGe_mul (by simpa using valGe_mul hW'a₁_ge hW'a₃_ge) hW'a₄_ge) (by omega)
      have h2 : ValGe v Q ψ hψ (W'.a₂ * W'.a₃ ^ 2) (n + 1) :=
        valGe_mono (valGe_mul hW'a₂_ge (valGe_pow hW'a₃_ge 2)) (by omega)
      have h3 : ValGe v Q ψ hψ (W'.a₄ ^ 2) (n + 1) :=
        valGe_mono (valGe_pow hW'a₄_ge 2) (by omega)
      have ht1 : ValGe v Q ψ hψ (W'.b₂ ^ 2 * (W'.a₁ * W'.a₃ * W'.a₄ - W'.a₂ * W'.a₃ ^ 2 + W'.a₄ ^ 2)) (n + 1) := by
        simpa using valGe_mul (valGe_pow hW'b₂_ge0 2) (valGe_add (valGe_sub h1 h2) h3)
      have ht2 : ValGe v Q ψ hψ (8 * W'.b₄ ^ 3) (n + 1) :=
        valGe_mono (valGe_mul (valGe_of_res (isUnram_natCast Q 8) (res_natCast hψ 8)) (valGe_pow hW'b₄_ge 3)) (by omega)
      have ht3 : ValGe v Q ψ hψ (27 * W'.a₃ ^ 4) (n + 1) :=
        valGe_mono (valGe_mul (valGe_of_res (isUnram_natCast Q 27) (res_natCast hψ 27)) (valGe_pow hW'a₃_ge 4)) (by omega)
      have ht4 : ValGe v Q ψ hψ (9 * W'.b₂ * W'.b₄ * W'.a₃ ^ 2) (n + 1) :=
        valGe_mono (valGe_mul (valGe_mul (valGe_mul
          (valGe_of_res (isUnram_natCast Q 9) (res_natCast hψ 9)) hW'b₂_ge0) hW'b₄_ge)
          (valGe_pow hW'a₃_ge 2)) (by omega)
      exact valGe_add (valGe_sub (valGe_sub ht1 ht2) ht3) ht4
    have hUa6_eq : W'.a₆ * U = WQ.Δ - R_err := by linear_combination -hΔ_split
    have hUa6_val := uval_add_eq_of_lt hWΔ_u hWΔ_ne
      (by rw [← hn_eq]; exact valGe_neg hR_ge)
    rw [← sub_eq_add_neg, ← hUa6_eq] at hUa6_val
    have ha6_ne : W'.a₆ ≠ 0 := left_ne_zero_of_mul hUa6_val.1
    refine ⟨ha6_ne, ?_⟩
    have hm := uval_mul v Q ψ hψ hW'a₆_u ha6_ne hU_u hU_unit.1
    rw [hUa6_val.2, hU_unit.2, add_zero, ← hn_eq] at hm
    exact hm.symm
  -- Find tangent slope roots α₀_bar ≠ β₀_bar of T^2 + DK.a₁ T - (DK.a₂ + 3 u₀) = 0 in kbar
  let P_tan : kbar[X] := X ^ 2 + C DK.a₁ * X - C (DK.a₂ + 3 * u₀)
  have hP_tan_deg : P_tan.natDegree = 2 := by
    have h1 : (X ^ 2 + C DK.a₁ * X - C (DK.a₂ + 3 * u₀) : kbar[X]) =
        X ^ 2 + (C DK.a₁ * X - C (DK.a₂ + 3 * u₀)) := by ring
    rw [show P_tan = _ from h1]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · calc (C DK.a₁ * X - C (DK.a₂ + 3 * u₀)).natDegree
          ≤ max (C DK.a₁ * X).natDegree (C (DK.a₂ + 3 * u₀)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
            (by rw [Polynomial.natDegree_C])
        _ < (X ^ 2 : kbar[X]).natDegree := by simp
  obtain ⟨α₀_bar, hα₀_bar_root⟩ := IsAlgClosed.exists_root P_tan (by rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hP_tan_deg; norm_num at hP_tan_deg), hP_tan_deg]; decide)
  have hα₀_bar_eq : α₀_bar ^ 2 + DK.a₁ * α₀_bar - (DK.a₂ + 3 * u₀) = 0 := by
    simpa [P_tan] using hα₀_bar_root
  have hder_bar_ne : 2 * α₀_bar + DK.a₁ ≠ 0 := by
    intro h0
    apply hb₂_DK_ne
    have hsq : (2 * α₀_bar + DK.a₁) ^ 2 =
        DK.a₁ ^ 2 + 4 * DK.a₂ + 12 * u₀ + 4 * (α₀_bar ^ 2 + DK.a₁ * α₀_bar - (DK.a₂ + 3 * u₀)) := by ring
    rw [h0, hα₀_bar_eq] at hsq
    linear_combination -hsq
  -- Lift α₀_bar to α₀_init in Obar^{I_Q}, then Hensel-lift α₀ mod p^{n+1} so α₀^2 + W'.a₁ α₀ - W'.a₂ ≡ 0 (mod p^{n+1})
  obtain ⟨α₀O, hα₀O_ψ, hα₀O_u⟩ := exists_unram_lift v Q ψ hψ α₀_bar
  have hα₀O_res : resRel Q ψ α₀O.val α₀_bar := hα₀O_ψ ▸ res_of_obar hψ α₀O
  have hW'a₂_res : resRel Q ψ W'.a₂ (DK.a₂ + 3 * u₀) :=
    res_add hψ ha₂_res (res_mul hψ (res_natCast hψ 3) hr_res)
  have hα₀_init_root : ValGe v Q ψ hψ (α₀O.val ^ 2 + W'.a₁ * α₀O.val - W'.a₂) 1 := by
    rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_sub (isUnram_add (isUnram_pow hα₀O_u 2)
      (isUnram_mul hW'a₁_ge.1 hα₀O_u)) hW'a₂_ge.1)]
    rw [← hα₀_bar_eq]
    exact res_sub hψ (res_add hψ (res_pow hψ hα₀O_res 2) (res_mul hψ ha₁_res hα₀O_res)) hW'a₂_res
  have hα₀_init_der := uval_eq_zero_of_res_ne_zero v Q ψ hψ
    (isUnram_add (isUnram_mul (isUnram_natCast Q 2) hα₀O_u) hW'a₁_ge.1)
    (res_add hψ (res_mul hψ (res_natCast hψ 2) hα₀O_res) ha₁_res) hder_bar_ne
  obtain ⟨α₀, hα₀_diff, hα₀_eq⟩ := hensel_alpha0_lift v Q ψ hψ W'.a₁ W'.a₂ α₀O.val
    hW'a₁_ge hW'a₂_ge (valGe_of_res hα₀O_u hα₀O_res) hα₀_init_root hα₀_init_der n
  have hα₀_res : resRel Q ψ α₀ α₀_bar := by
    have h0 := (valGe_one_iff_res_zero v Q ψ hψ hα₀_diff.1).mp hα₀_diff
    simpa using res_add hψ h0 hα₀O_res
  have hα₀_u : IsUnram Q α₀ := by
    have : α₀ = (α₀ - α₀O.val) + α₀O.val := by ring
    rw [this]; exact isUnram_add hα₀_diff.1 hα₀O_u
  have hα₀_ge : ValGe v Q ψ hψ α₀ 0 := valGe_of_res hα₀_u hα₀_res
  let β₀ : Qbar := -W'.a₁ - α₀
  have hβ₀_ge : ValGe v Q ψ hψ β₀ 0 := valGe_sub (valGe_neg hW'a₁_ge) hα₀_ge
  have hβ₀_res : resRel Q ψ β₀ (-DK.a₁ - α₀_bar) := res_sub hψ (res_neg ha₁_res) hα₀_res
  have hαβ_res : resRel Q ψ (α₀ - β₀) (2 * α₀_bar + DK.a₁) := by
    have : α₀ - β₀ = 2 * α₀ + W'.a₁ := by simp [β₀]; ring
    rw [this]; exact res_add hψ (res_mul hψ (res_natCast hψ 2) hα₀_res) ha₁_res
  have hαβ_unit : α₀ - β₀ ≠ 0 ∧ uval v Q ψ hψ (α₀ - β₀) = 0 :=
    uval_eq_zero_of_res_ne_zero v Q ψ hψ (isUnram_sub hα₀_u hβ₀_ge.1) hαβ_res hder_bar_ne
  have hβα_unit : β₀ - α₀ ≠ 0 ∧ uval v Q ψ hψ (β₀ - α₀) = 0 := by
    have : β₀ - α₀ = -(α₀ - β₀) := by ring
    rw [this]
    exact ⟨neg_ne_zero.mpr hαβ_unit.1,
      (uval_neg v Q ψ hψ (isUnram_sub hα₀_u hβ₀_ge.1) hαβ_unit.1).trans hαβ_unit.2⟩
  -- For any singular inertia-fixed point P = (x, y), characterize its shifted coords (x', y') and branch invariant k(P)
  have hsing_char : ∀ (P : (W.toAffine.baseChange Qbar).Point), fix P → ¬ good P →
      ∃ (x y : Qbar) (h : (W.toAffine.baseChange Qbar).Nonsingular x y),
        P = Affine.Point.some x y h ∧
        ValGe v Q ψ hψ (x - r) 1 ∧ ValGe v Q ψ hψ (y - s) 1 := by
    intro P hP_fix hP_ng
    dsimp only [good] at hP_ng
    push Not at hP_ng
    obtain ⟨x, y, hns, u, w, hP_eq, hx_res, hy_res, hsing⟩ := hP_ng
    have hxy_u := isUnram_of_fix hP_fix hP_eq
    have h_eq : DK.toAffine.Equation u w := by
      rw [Affine.equation_iff]
      have hweq := hns.left; rw [Affine.equation_iff] at hweq
      have hL := res_add hψ (res_add hψ (res_pow hψ hy_res 2)
        (res_mul hψ (res_mul hψ ha₁_res hx_res) hy_res)) (res_mul hψ ha₃_res hy_res)
      have hR := res_add hψ (res_add hψ (res_add hψ (res_pow hψ hx_res 3)
        (res_mul hψ ha₂_res (res_pow hψ hx_res 2))) (res_mul hψ ha₄_res hx_res)) ha₆_res
      change resRel Q ψ (y ^ 2 + WQ.a₁ * x * y + WQ.a₃ * y) _ at hL
      change resRel Q ψ (x ^ 3 + WQ.a₂ * x ^ 2 + WQ.a₄ * x + WQ.a₆) _ at hR
      rw [hweq] at hL
      exact res_unique hψ hL hR
    have ⟨hu, hw⟩ := nodal_unique_singular DK h0_eq hsing₀ h_eq hsing
    subst hu; subst hw
    refine ⟨x, y, hns, hP_eq, ?_, ?_⟩
    · rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_sub hxy_u.1 hr_u)]
      simpa using res_sub hψ hx_res hr_res
    · rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_sub hxy_u.2 hs_u)]
      simpa using res_sub hψ hy_res hs_res
  -- Branch invariant for any shifted singular point (x', y') on W'
  have hbranch_inv : ∀ (x' y' : Qbar),
      y' ^ 2 + W'.a₁ * x' * y' + W'.a₃ * y' = x' ^ 3 + W'.a₂ * x' ^ 2 + W'.a₄ * x' + W'.a₆ →
      ValGe v Q ψ hψ x' 1 → ValGe v Q ψ hψ y' 1 →
      ∃ (α : Qbar) (k : ℕ), 1 ≤ k ∧ k < n ∧
        ValGe v Q ψ hψ (α - α₀) 1 ∧
        ValGe v Q ψ hψ (α ^ 2 + W'.a₁ * α - (W'.a₂ + x')) (n + 1) ∧
        y' - x' * α ≠ 0 ∧ uval v Q ψ hψ (y' - x' * α) = (k : ℤ) ∧
        y' - x' * (-W'.a₁ - α) ≠ 0 ∧ uval v Q ψ hψ (y' - x' * (-W'.a₁ - α)) = ((n - k : ℕ) : ℤ) := by
    intro x' y' heq hx' hy'
    have hα_der : 2 * α₀ + W'.a₁ ≠ 0 ∧ uval v Q ψ hψ (2 * α₀ + W'.a₁) = 0 := by
      have : 2 * α₀ + W'.a₁ = α₀ - β₀ := by simp [β₀]; ring
      rw [this]; exact hαβ_unit
    obtain ⟨α, hα_diff, hα_eq⟩ :=
      hensel_branch_at_x v Q ψ hψ W'.a₁ W'.a₂ α₀ hW'a₁_ge hW'a₂_ge hα₀_ge
        (valGe_mono hα₀_eq (by omega)) hα_der x' hx' n
    have hα_u : IsUnram Q α := by
      have : α = (α - α₀) + α₀ := by ring
      rw [this]; exact isUnram_add hα_diff.1 hα₀_u
    have hα_ge0 : ValGe v Q ψ hψ α 0 := by
      have : α = (α - α₀) + α₀ := by ring
      rw [this]; exact valGe_add (valGe_mono hα_diff (by omega)) hα₀_ge
    let β := -W'.a₁ - α
    have hβ_ge0 : ValGe v Q ψ hψ β 0 := valGe_sub (valGe_neg hW'a₁_ge) hα_ge0
    let u := y' - x' * α
    let w := y' - x' * β
    have hu_ge1 : ValGe v Q ψ hψ u 1 := valGe_sub hy' (by simpa using valGe_mul hx' hα_ge0)
    have hw_ge1 : ValGe v Q ψ hψ w 1 := valGe_sub hy' (by simpa using valGe_mul hx' hβ_ge0)
    -- u * w = W'.a₆ + (W'.a₄ * x' - W'.a₃ * y' - x'^2 * (α^2 + W'.a₁ * α - (W'.a₂ + x')))
    have huw_eq : u * w = W'.a₆ +
        (W'.a₄ * x' - W'.a₃ * y' - x' ^ 2 * (α ^ 2 + W'.a₁ * α - (W'.a₂ + x'))) := by
      dsimp only [u, w, β]
      linear_combination heq
    have herr : ValGe v Q ψ hψ
        (W'.a₄ * x' - W'.a₃ * y' - x' ^ 2 * (α ^ 2 + W'.a₁ * α - (W'.a₂ + x'))) (n + 1) := by
      have h1 := valGe_mono (valGe_mul hW'a₄_ge hx') (by omega : (n : ℤ) + 1 ≤ (n + 1) + 1)
      have h2 := valGe_mono (valGe_mul hW'a₃_ge hy') (by omega : (n : ℤ) + 1 ≤ (n + 1) + 1)
      have h3 := valGe_mono (valGe_mul (valGe_pow hx' 2) hα_eq) (by omega : (n : ℤ) + 1 ≤ 2 * 1 + (n + 1))
      exact valGe_sub (valGe_sub h1 h2) h3
    have huw_val := uval_add_eq_of_lt hW'a₆_u hW'a₆_val.1 (by rw [hW'a₆_val.2]; exact herr)
    rw [← huw_eq] at huw_val
    have hu_ne : u ≠ 0 := left_ne_zero_of_mul huw_val.1
    have hw_ne : w ≠ 0 := right_ne_zero_of_mul huw_val.1
    have hsum : uval v Q ψ hψ u + uval v Q ψ hψ w = (n : ℤ) := by
      rw [← uval_mul v Q ψ hψ hu_ge1.1 hu_ne hw_ge1.1 hw_ne, huw_val.2, hW'a₆_val.2]
    have hu_pos : 1 ≤ uval v Q ψ hψ u := hu_ge1.2.resolve_left hu_ne
    have hw_pos : 1 ≤ uval v Q ψ hψ w := hw_ge1.2.resolve_left hw_ne
    let k : ℕ := (uval v Q ψ hψ u).toNat
    have hk_eq : (k : ℤ) = uval v Q ψ hψ u := Int.toNat_of_nonneg (by omega)
    have hk_ge : 1 ≤ k := by omega
    have hk_lt : k < n := by omega
    have hnk_eq : ((n - k : ℕ) : ℤ) = uval v Q ψ hψ w := by omega
    exact ⟨α, k, hk_ge, hk_lt, hα_diff, hα_eq, hu_ne, hk_eq.symm, hw_ne, hnk_eq.symm⟩
  -- Key lemma: the deviation α - α₀ actually has ValGe (α - α₀) m whenever ValGe x' m (m ≤ n+1)
  have hα_dev : ∀ {α x' : Qbar} {m : ℤ}, 1 ≤ m → m ≤ n + 1 →
      ValGe v Q ψ hψ (α - α₀) 1 →
      ValGe v Q ψ hψ (α ^ 2 + W'.a₁ * α - (W'.a₂ + x')) (n + 1) →
      ValGe v Q ψ hψ x' m →
      ValGe v Q ψ hψ (α - α₀) m := by
    intro α x' m hm1 hmn hdiff hα_eq hx'
    have hident : (α - α₀) * ((2 * α₀ + W'.a₁) + (α - α₀)) =
        (α ^ 2 + W'.a₁ * α - (W'.a₂ + x')) - (α₀ ^ 2 + W'.a₁ * α₀ - W'.a₂) + x' := by ring
    have hfac_u : IsUnram Q (2 * α₀ + W'.a₁) :=
      isUnram_add (isUnram_mul (isUnram_natCast Q 2) hα₀_u) hW'a₁_ge.1
    have hder_unit : 2 * α₀ + W'.a₁ ≠ 0 ∧ uval v Q ψ hψ (2 * α₀ + W'.a₁) = 0 := by
      have : 2 * α₀ + W'.a₁ = α₀ - β₀ := by simp [β₀]; ring
      rw [this]; exact hαβ_unit
    have hfac := uval_add_eq_of_lt hfac_u hder_unit.1 (by rw [hder_unit.2]; exact hdiff)
    have hrhs : ValGe v Q ψ hψ
        ((α ^ 2 + W'.a₁ * α - (W'.a₂ + x')) - (α₀ ^ 2 + W'.a₁ * α₀ - W'.a₂) + x') m :=
      valGe_add (valGe_sub (valGe_mono hα_eq hmn) (valGe_mono hα₀_eq hmn)) hx'
    rw [← hident] at hrhs
    refine ⟨hdiff.1, ?_⟩
    by_cases hd0 : α - α₀ = 0
    · exact Or.inl hd0
    · right
      have hprod_ne : (α - α₀) * ((2 * α₀ + W'.a₁) + (α - α₀)) ≠ 0 := mul_ne_zero hd0 hfac.1
      have hge := hrhs.2.resolve_left hprod_ne
      rw [uval_mul v Q ψ hψ hdiff.1 hd0 (isUnram_add hfac_u hdiff.1) hfac.1, hfac.2, hder_unit.2, add_zero] at hge
      exact hge
  -- Uniqueness of k(P): does not depend on α! Define k(P) via Classical.choose on hbranch_inv
  -- Main chord lemma: if P₁, P₂ are singular inertia-fixed points with the same k, then good (P₁ - P₂)!
  have hsame_k_good : ∀ (P₁ P₂ : (W.toAffine.baseChange Qbar).Point) (k : ℕ),
      1 ≤ k → k < n →
      ∀ (x₁ y₁ : Qbar) (h₁ : (W.toAffine.baseChange Qbar).Nonsingular x₁ y₁),
        P₁ = Affine.Point.some x₁ y₁ h₁ →
        ValGe v Q ψ hψ (x₁ - r) 1 → ValGe v Q ψ hψ (y₁ - s) 1 →
        (∃ α₁, ValGe v Q ψ hψ (α₁ - α₀) 1 ∧
          ValGe v Q ψ hψ (α₁ ^ 2 + W'.a₁ * α₁ - (W'.a₂ + (x₁ - r))) (n + 1) ∧
          (y₁ - s) - (x₁ - r) * α₁ ≠ 0 ∧ uval v Q ψ hψ ((y₁ - s) - (x₁ - r) * α₁) = (k : ℤ) ∧
          (y₁ - s) - (x₁ - r) * (-W'.a₁ - α₁) ≠ 0 ∧
            uval v Q ψ hψ ((y₁ - s) - (x₁ - r) * (-W'.a₁ - α₁)) = ((n - k : ℕ) : ℤ)) →
      ∀ (x₂ y₂ : Qbar) (h₂ : (W.toAffine.baseChange Qbar).Nonsingular x₂ y₂),
        P₂ = Affine.Point.some x₂ y₂ h₂ →
        ValGe v Q ψ hψ (x₂ - r) 1 → ValGe v Q ψ hψ (y₂ - s) 1 →
        (∃ α₂, ValGe v Q ψ hψ (α₂ - α₀) 1 ∧
          ValGe v Q ψ hψ (α₂ ^ 2 + W'.a₁ * α₂ - (W'.a₂ + (x₂ - r))) (n + 1) ∧
          (y₂ - s) - (x₂ - r) * α₂ ≠ 0 ∧ uval v Q ψ hψ ((y₂ - s) - (x₂ - r) * α₂) = (k : ℤ) ∧
          (y₂ - s) - (x₂ - r) * (-W'.a₁ - α₂) ≠ 0 ∧
            uval v Q ψ hψ ((y₂ - s) - (x₂ - r) * (-W'.a₁ - α₂)) = ((n - k : ℕ) : ℤ)) →
      good (P₁ - P₂) :=
    fun P₁ P₂ k hk1 hkn x₁ y₁ h₁ hP₁ hx₁' hy₁' hbr₁ x₂ y₂ h₂ hP₂ hx₂' hy₂' hbr₂ =>
      mult_comp_chord_good v Q ψ hψ W D r s u₀ w₀ n α₀
        ha₁_res ha₂_res ha₃_res ha₄_res ha₆_res ha₁_ge ha₂_ge ha₃_ge ha₄_ge
        h0_eq hsing₀ hr_res hr_u hs_u W' rfl
        hW'a₁_ge hW'a₂_ge hW'a₃_ge hW'a₄_ge hα₀_u hα₀_ge hα₀_eq
        hαβ_unit hβα_unit hα_dev P₁ P₂ k hk1 hkn x₁ y₁ h₁ hP₁ hx₁' hy₁' hbr₁
        x₂ y₂ h₂ hP₂ hx₂' hy₂' hbr₂
  -- Assemble the finite list L of at most n representatives: 0 plus one per k ∈ {1, ..., n-1}
  let HasK (k : ℕ) (P : (W.toAffine.baseChange Qbar).Point) : Prop :=
    fix P ∧ ∃ (x y : Qbar) (h : (W.toAffine.baseChange Qbar).Nonsingular x y),
      P = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - r) 1 ∧ ValGe v Q ψ hψ (y - s) 1 ∧
      ∃ α, ValGe v Q ψ hψ (α - α₀) 1 ∧
        ValGe v Q ψ hψ (α ^ 2 + W'.a₁ * α - (W'.a₂ + (x - r))) (n + 1) ∧
        (y - s) - (x - r) * α ≠ 0 ∧ uval v Q ψ hψ ((y - s) - (x - r) * α) = (k : ℤ) ∧
        (y - s) - (x - r) * (-W'.a₁ - α) ≠ 0 ∧
          uval v Q ψ hψ ((y - s) - (x - r) * (-W'.a₁ - α)) = ((n - k : ℕ) : ℤ)
  let L : List (W.toAffine.baseChange Qbar).Point :=
    0 :: (List.range n).flatMap (fun k => if h : ∃ P, HasK k P then [h.choose] else [])
  refine ⟨L, ?_, ?_⟩
  · intro T hT
    simp only [L, List.mem_cons, List.mem_flatMap, List.mem_range] at hT
    rcases hT with rfl | ⟨k, _, hTk⟩
    · intro τ _; exact map_zero _
    · by_cases hk : ∃ P, HasK k P
      · rw [dif_pos hk, List.mem_singleton] at hTk
        rw [hTk]; exact hk.choose_spec.1
      · rw [dif_neg hk] at hTk; simp at hTk
  · intro P hP
    by_cases hPg : good P
    · refine ⟨0, List.mem_cons_self, ?_⟩
      simpa only [sub_zero] using hPg
    · obtain ⟨x, y, hns, hP_eq, hx', hy'⟩ := hsing_char P hP hPg
      have hweq' : (y - s) ^ 2 + W'.a₁ * (x - r) * (y - s) + W'.a₃ * (y - s) =
          (x - r) ^ 3 + W'.a₂ * (x - r) ^ 2 + W'.a₄ * (x - r) + W'.a₆ := by
        have hweq := hns.left
        rw [Affine.equation_iff] at hweq
        have htr := (shifted_equation WQ r s (x - r) (y - s)).mp
          (by simpa only [sub_add_cancel] using hweq)
        exact htr
      obtain ⟨α, k, hk1, hkn, hα_d, hα_e, hu_ne, hu_v, hw_ne, hw_v⟩ :=
        hbranch_inv (x - r) (y - s) hweq' hx' hy'
      have hP_hasK : HasK k P :=
        ⟨hP, x, y, hns, hP_eq, hx', hy', α, hα_d, hα_e, hu_ne, hu_v, hw_ne, hw_v⟩
      have hex : ∃ Q, HasK k Q := ⟨P, hP_hasK⟩
      let T := hex.choose
      have hT_mem : T ∈ L := by
        simp only [L, List.mem_cons, List.mem_flatMap, List.mem_range]
        right
        refine ⟨k, hkn, ?_⟩
        rw [dif_pos hex, List.mem_singleton]
      obtain ⟨_, xT, yT, hTns, hT_eq, hxT', hyT', αT, hαT_d, hαT_e, huT_ne, huT_v, hwT_ne, hwT_v⟩ :=
        hex.choose_spec
      exact ⟨T, hT_mem, hsame_k_good P T k hk1 hkn x y hns hP_eq hx' hy'
        ⟨α, hα_d, hα_e, hu_ne, hu_v, hw_ne, hw_v⟩
        xT yT hTns hT_eq hxT' hyT' ⟨αT, hαT_d, hαT_e, huT_ne, huT_v, hwT_ne, hwT_v⟩⟩

end OMA.HasseWeil_MultComp_Proof

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro v Q ψ hψ E hE R k hg D hc cres W hW _hWm c1 c2 c3 c4 c6 res fix good
  exact OMA.HasseWeil_MultComp_Proof.mult_comp_main v Q ψ hψ E hE hg hc W hW c1 c2 c3 c4 c6
