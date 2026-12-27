import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Source: proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.lean
-- Reuses basic residue-relation (resRel) and Weierstrass slope identities from the sibling H1 proof,
-- together with the exact unramified DVR engine (uval/ValGe) from the multiplicative-reduction sibling.

/-!
# Component group bound (|Phi| <= 4) for additive reduction (Tate algorithm)

Proves `H3`: for a minimal Weierstrass curve `W` over `ℚ` with additive reduction at `v`
(`D.c₄ = 0`, `¬ HasGoodReduction`), there is a list `L` of at most 4 points representing
every inertia-fixed point modulo good-reduction points.
-/

namespace OMA.HasseWeil_AddComp_Proof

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

/- ### Section 5: Frobenius on `k = ZMod p`, integer shifts, and minimality contradiction -/

private lemma res_intCast {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) (n : ℤ) :
    resRel Q ψ (n : Qbar) (n : AlgebraicClosure k) :=
  ⟨(n : Obar), 1, (notMem_Q_iff hψ 1).mpr (by rw [map_one]; exact one_ne_zero),
    by simp, by simp⟩

private lemma isUnram_intCast (Q : Ideal Obar) (n : ℤ) : IsUnram Q (n : Qbar) :=
  fun τ _ => map_intCast τ n

private lemma uval_prime_pow (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (d : ℕ) :
    uval v Q ψ hψ (((primesEquiv v).val : Qbar) ^ d) = (d : ℤ) := by
  let p : Nat.Primes := primesEquiv v
  have hp_ne : (p.val : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  induction d with
  | zero =>
    rw [pow_zero]
    exact (uval_eq_zero_of_res_ne_zero v Q ψ hψ (isUnram_natCast Q 1)
      (by simpa using res_natCast hψ 1) one_ne_zero).2
  | succ k ih =>
    rw [pow_succ, uval_mul v Q ψ hψ (isUnram_pow (isUnram_natCast Q p.val) k) (pow_ne_zero k hp_ne)
      (isUnram_natCast Q p.val) hp_ne, ih, uval_prime v Q ψ hψ]
    push_cast; ring

private lemma valGe_prime (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) :
    ValGe v Q ψ hψ ((primesEquiv v).val : Qbar) 1 :=
  ⟨isUnram_natCast Q (primesEquiv v).val, Or.inr (by rw [uval_prime v Q ψ hψ])⟩

private lemma charP_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) (primesEquiv v).val := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  exact (RingHom.charP_iff_charP e.toRingHom (p : ℕ)).mpr inferInstance

private lemma frob_residueField (v : HeightOneSpectrum (𝓞 ℚ))
    (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :
    a ^ (primesEquiv v).val = a := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  apply e.injective
  rw [map_pow]
  exact ZMod.pow_card (e a)

private lemma exists_nat_of_frob_eq (v : HeightOneSpectrum (𝓞 ℚ))
    {u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (hu : u ^ (primesEquiv v).val = u) :
    ∃ m : ℕ, (m : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) = u := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  have : CharP k p := charP_residueField v
  have : CharP kbar p := RingHom.charP_iff_charP (algebraMap k kbar) p |>.mp inferInstance
  let S : Finset kbar := (Finset.range p).image (fun i : ℕ => (i : kbar))
  have hS_inj : Set.InjOn (fun i : ℕ => (i : kbar)) (Finset.range p : Set ℕ) := by
    intro i hi j hj hij
    dsimp only at hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have h0 : ((j - i : ℕ) : kbar) = 0 := by
        rw [Nat.cast_sub hlt.le, hij, sub_self]
      have hdvd : (p : ℕ) ∣ (j - i) := (CharP.cast_eq_zero_iff kbar p _).mp h0
      have hpos : 0 < j - i := by omega
      have hle : (p : ℕ) ≤ j - i := Nat.le_of_dvd hpos hdvd
      omega
    · exact heq
    · have h0 : ((i - j : ℕ) : kbar) = 0 := by
        rw [Nat.cast_sub hgt.le, hij, sub_self]
      have hdvd : (p : ℕ) ∣ (i - j) := (CharP.cast_eq_zero_iff kbar p _).mp h0
      have hpos : 0 < i - j := by omega
      have hle : (p : ℕ) ≤ i - j := Nat.le_of_dvd hpos hdvd
      omega
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  let P : kbar[X] := X ^ (p : ℕ) - X
  have hp_gt1 : 1 < (p : ℕ) := p.2.one_lt
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : kbar[X] => f.coeff (p : ℕ)) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ite_true] at hc
    have hp1 : (1 : ℕ) ≠ (p : ℕ) := by omega
    rw [if_neg hp1, sub_zero] at hc
    exact one_ne_zero hc
  have hP_deg : P.natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · simp; omega
  have hnat_frob : ∀ m : ℕ, ((m : kbar) ^ (p : ℕ)) = (m : kbar) := by
    intro m
    have h1 : (m : k) ^ (p : ℕ) = (m : k) := frob_residueField v (m : k)
    have h2 := congrArg (algebraMap k kbar) h1
    rw [map_pow, map_natCast] at h2
    exact h2
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨i, _, rfl⟩ := ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hnat_frob i]
  by_cases huS : u ∈ S
  · rw [Finset.mem_image] at huS
    obtain ⟨i, _, rfl⟩ := huS
    exact ⟨i, rfl⟩
  · exfalso
    have hu_root : u ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      dsimp only [P]
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr hu
    have hins_sub : insert u S ⊆ P.roots.toFinset := Finset.insert_subset_iff.mpr ⟨hu_root, hS_sub⟩
    have hcard_le : (insert u S).card ≤ P.roots.toFinset.card := Finset.card_le_card hins_sub
    rw [Finset.card_insert_of_notMem huS, hS_card] at hcard_le
    have hroots_le : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega

private lemma singular_frob_int (v : HeightOneSpectrum (𝓞 ℚ))
    (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    {u₀ w₀ : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (h0_eq : (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).toAffine.Equation u₀ w₀)
    (hsing₀ : ¬ (D.baseChange (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).toAffine.Nonsingular u₀ w₀) :
    ∃ r₀ t₀ : ℤ,
      (r₀ : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) = u₀ ∧
      (t₀ : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) = w₀ := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  have : CharP k p := charP_residueField v
  have : CharP kbar p := RingHom.charP_iff_charP (algebraMap k kbar) p |>.mp inferInstance
  let DK : WeierstrassCurve kbar := D.baseChange kbar
  let frob : kbar →+* kbar := frobenius kbar p
  have hfrob_k : ∀ a : k, frob (algebraMap k kbar a) = algebraMap k kbar a := by
    intro a
    change (algebraMap k kbar a) ^ (p : ℕ) = algebraMap k kbar a
    rw [← map_pow, frob_residueField v a]
  have hfa1 : frob DK.a₁ = DK.a₁ := hfrob_k D.a₁
  have hfa2 : frob DK.a₂ = DK.a₂ := hfrob_k D.a₂
  have hfa3 : frob DK.a₃ = DK.a₃ := hfrob_k D.a₃
  have hfa4 : frob DK.a₄ = DK.a₄ := hfrob_k D.a₄
  have hfa6 : frob DK.a₆ = DK.a₆ := hfrob_k D.a₆
  have hfrob_apply : ∀ x : kbar, frob x = x ^ (p : ℕ) := fun _ => rfl
  have hfrob_eq : DK.toAffine.Equation (u₀ ^ (p : ℕ)) (w₀ ^ (p : ℕ)) := by
    rw [Affine.equation_iff] at h0_eq ⊢
    have h := congrArg frob h0_eq
    simp only [map_add, map_mul, map_pow] at h
    change frob w₀ ^ 2 + frob DK.a₁ * frob u₀ * frob w₀ + frob DK.a₃ * frob w₀ =
      frob u₀ ^ 3 + frob DK.a₂ * frob u₀ ^ 2 + frob DK.a₄ * frob u₀ + frob DK.a₆ at h
    rw [hfa1, hfa2, hfa3, hfa4, hfa6] at h
    simpa only [hfrob_apply] using h
  have h0_der : DK.a₁ * w₀ - (3 * u₀ ^ 2 + 2 * DK.a₂ * u₀ + DK.a₄) = 0 ∧
      2 * w₀ + DK.a₁ * u₀ + DK.a₃ = 0 := by
    rw [Affine.nonsingular_iff', not_and_or] at hsing₀
    rcases hsing₀ with hne | hd
    · exact (hne h0_eq).elim
    · push Not at hd; exact hd
  have hfrob_sing : ¬ DK.toAffine.Nonsingular (u₀ ^ (p : ℕ)) (w₀ ^ (p : ℕ)) := by
    rw [Affine.nonsingular_iff', not_and_or]
    right; push Not
    constructor
    · have h := congrArg frob h0_der.1
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] at h
      rw [hfa1, hfa2, hfa4] at h
      simpa only [hfrob_apply] using h
    · have h := congrArg frob h0_der.2
      simp only [map_add, map_mul, map_ofNat, map_zero] at h
      rw [hfa1, hfa3] at h
      simpa only [hfrob_apply] using h
  have ⟨hu_fix, hw_fix⟩ := nodal_unique_singular DK h0_eq hsing₀ hfrob_eq hfrob_sing
  obtain ⟨r₀, hr₀⟩ := exists_nat_of_frob_eq v hu_fix
  obtain ⟨t₀, ht₀⟩ := exists_nat_of_frob_eq v hw_fix
  exact ⟨(r₀ : ℤ), (t₀ : ℤ), by simpa using hr₀, by simpa using ht₀⟩

private lemma exists_int_double_quad_root (v : HeightOneSpectrum (𝓞 ℚ))
    {a b : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (ha : a ^ (primesEquiv v).val = a) (hb : b ^ (primesEquiv v).val = b)
    (hdisc : a ^ 2 + 4 * b = 0) :
    ∃ c : ℤ,
      a + 2 * (c : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) = 0 ∧
      b - (c : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) * a -
        (c : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ^ 2 = 0 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  obtain ⟨ma, hma⟩ := exists_nat_of_frob_eq v ha
  obtain ⟨mb, hmb⟩ := exists_nat_of_frob_eq v hb
  have : CharP k p := charP_residueField v
  have : CharP kbar p := RingHom.charP_iff_charP (algebraMap k kbar) p |>.mp inferInstance
  by_cases h2 : (2 : kbar) = 0
  · -- Characteristic 2: p = 2, a^2 = 0 => a = 0, take c = mb (since mb^2 = mb in char 2)
    have ha2 : a ^ 2 = 0 := by
      have h4 : (4 : kbar) = 0 := by
        have : (4 : kbar) = 2 * 2 := by norm_num
        rw [this, h2, mul_zero]
      rw [h4, zero_mul, add_zero] at hdisc
      exact hdisc
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero ha2
    have hp2 : (p : ℕ) = 2 := by
      have hdvd : (p : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff kbar p 2).mp (by simpa using h2)
      exact (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hdvd
    refine ⟨(mb : ℤ), ?_, ?_⟩
    · rw [ha0, zero_add, h2, zero_mul]
    · simp only [Int.cast_natCast, hmb, ha0, mul_zero, sub_zero]
      have hb2 : b ^ 2 = b := by rw [← hp2]; exact hb
      rw [hb2, sub_self]
  · -- Characteristic ≠ 2: 2 is invertible in ZMod p, pick c lifting -a / 2
    let c_bar : kbar := -a * (2 : kbar)⁻¹
    have hc_frob : c_bar ^ (p : ℕ) = c_bar := by
      have h2f : (2 : kbar) ^ (p : ℕ) = (2 : kbar) := by
        have h1 : (2 : k) ^ (p : ℕ) = (2 : k) := frob_residueField v 2
        have h := congrArg (algebraMap k kbar) h1
        simpa only [map_pow, map_ofNat] using h
      have hp_odd : Odd (p : ℕ) := by
        rcases p.2.eq_two_or_odd with hp2 | hodd
        · exfalso; apply h2
          have : ((p : ℕ) : kbar) = 0 := CharP.cast_eq_zero kbar p
          rw [hp2] at this; simpa using this
        · exact Nat.odd_iff.mpr hodd
      dsimp only [c_bar]
      rw [mul_pow, neg_pow, hp_odd.neg_one_pow, inv_pow, ha, h2f]
      ring
    obtain ⟨mc, hmc⟩ := exists_nat_of_frob_eq v hc_frob
    refine ⟨(mc : ℤ), ?_, ?_⟩
    · simp only [Int.cast_natCast, hmc, c_bar]
      field_simp [h2]; ring
    · simp only [Int.cast_natCast, hmc, c_bar]
      field_simp [h2]
      linear_combination hdisc

private lemma cubic_unique_mult_root {F : Type*} [Field F] (b₂ b₄ b₆ α β : F)
    (hPα : α ^ 3 + b₂ * α ^ 2 + b₄ * α + b₆ = 0)
    (hP'α : 3 * α ^ 2 + 2 * b₂ * α + b₄ = 0)
    (hPβ : β ^ 3 + b₂ * β ^ 2 + b₄ * β + b₆ = 0)
    (hP'β : 3 * β ^ 2 + 2 * b₂ * β + b₄ = 0) : α = β := by
  set h := β - α
  have h3 : h ^ 3 = 0 := by
    linear_combination -2 * hPβ + 2 * hPα + h * hP'β + h * hP'α
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h3)).symm

private lemma exists_int_cubic_mult_root (v : HeightOneSpectrum (𝓞 ℚ))
    {b₂ b₄ b₆ α : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))}
    (hb₂ : b₂ ^ (primesEquiv v).val = b₂)
    (hb₄ : b₄ ^ (primesEquiv v).val = b₄)
    (hb₆ : b₆ ^ (primesEquiv v).val = b₆)
    (hPα : α ^ 3 + b₂ * α ^ 2 + b₄ * α + b₆ = 0)
    (hP'α : 3 * α ^ 2 + 2 * b₂ * α + b₄ = 0) :
    ∃ r : ℤ,
      (r : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ^ 3 +
        b₂ * (r : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ^ 2 +
        b₄ * (r : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) + b₆ = 0 ∧
      3 * (r : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ^ 2 +
        2 * b₂ * (r : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) + b₄ = 0 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  have : CharP k p := charP_residueField v
  have : CharP kbar p := RingHom.charP_iff_charP (algebraMap k kbar) p |>.mp inferInstance
  let frob : kbar →+* kbar := frobenius kbar p
  have hfrob_apply : ∀ x : kbar, frob x = x ^ (p : ℕ) := fun _ => rfl
  have hP_frob : (α ^ (p : ℕ)) ^ 3 + b₂ * (α ^ (p : ℕ)) ^ 2 + b₄ * (α ^ (p : ℕ)) + b₆ = 0 := by
    have h := congrArg frob hPα
    simp only [map_add, map_mul, map_pow, map_zero] at h
    simp only [hfrob_apply] at h
    dsimp only [p] at h ⊢
    rwa [hb₂, hb₄, hb₆] at h
  have hP'_frob : 3 * (α ^ (p : ℕ)) ^ 2 + 2 * b₂ * (α ^ (p : ℕ)) + b₄ = 0 := by
    have h := congrArg frob hP'α
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    simp only [hfrob_apply] at h
    dsimp only [p] at h ⊢
    rwa [hb₂, hb₄] at h
  have hα_fix : α ^ (p : ℕ) = α := (cubic_unique_mult_root b₂ b₄ b₆ α (α ^ (p : ℕ)) hPα hP'α hP_frob hP'_frob).symm
  obtain ⟨mr, hmr⟩ := exists_nat_of_frob_eq v hα_fix
  refine ⟨(mr : ℤ), ?_, ?_⟩
  · simpa only [Int.cast_natCast, hmr] using hPα
  · simpa only [Int.cast_natCast, hmr] using hP'α

-- Rational element with ValGe ≥ 0 has denominator coprime to p, hence lies in R = v.adicCompletionIntegers ℚ
private lemma rat_valGe_zero_not_dvd_den (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {q : ℚ}
    (hq : ValGe v Q ψ hψ (algebraMap ℚ Qbar q) 0) :
    ¬ ((primesEquiv v).val ∣ q.den) := by
  let p : Nat.Primes := primesEquiv v
  intro hdvd
  have hnot_num : ¬ ((p : ℤ) ∣ q.num) := by
    intro hnum
    have hna : (p : ℕ) ∣ q.num.natAbs := Int.natCast_dvd.mp hnum
    have h1 : (p : ℕ) ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hna hdvd
    rw [q.reduced] at h1
    exact p.2.not_dvd_one h1
  have hnum_ne : (q.num : Qbar) ≠ 0 := by
    intro h0
    have hz : q.num = 0 := Int.cast_eq_zero.mp h0
    rw [hz] at hnot_num; exact hnot_num (dvd_zero _)
  have hden_ne : (q.den : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_ne : algebraMap ℚ Qbar q ≠ 0 := by
    have hq0 : q ≠ 0 := fun h => hnum_ne (by simp [h])
    exact (map_ne_zero (algebraMap ℚ Qbar)).mpr hq0
  have hq_eq : algebraMap ℚ Qbar q = (q.num : Qbar) / (q.den : Qbar) := by
    simp [Rat.cast_def]
  have hnum_res : resRel Q ψ (q.num : Qbar) (q.num : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) :=
    res_intCast hψ q.num
  have hnum_res_ne : (q.num : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ≠ 0 := by
    intro h0
    apply intCast_residueField_ne_zero v hnot_num
    apply (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).injective
    simpa only [map_intCast, map_zero] using h0
  have hnum_v0 : uval v Q ψ hψ (q.num : Qbar) = 0 :=
    (uval_eq_zero_of_res_ne_zero v Q ψ hψ (isUnram_intCast Q q.num) hnum_res hnum_res_ne).2
  have hden_ge1 : 1 ≤ uval v Q ψ hψ (q.den : Qbar) := by
    obtain ⟨d, hd⟩ := hdvd
    have hden_res0 : resRel Q ψ (q.den : Qbar) 0 := by
      have h0 : ((q.den : ℕ) : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) = 0 := by
        rw [hd, Nat.cast_mul]
        have hp0 := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
          (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))))
          (natCast_prime_residueField_eq_zero v)
        simp only [map_natCast, map_zero] at hp0
        rw [hp0, zero_mul]
      rw [← h0]; exact res_natCast hψ q.den
    exact ((valGe_one_iff_res_zero v Q ψ hψ (isUnram_natCast Q q.den)).mpr hden_res0).2.resolve_left hden_ne
  have hval_q : uval v Q ψ hψ (algebraMap ℚ Qbar q) = uval v Q ψ hψ (q.num : Qbar) - uval v Q ψ hψ (q.den : Qbar) := by
    rw [hq_eq]
    exact uval_div v Q ψ hψ (isUnram_intCast Q q.num) hnum_ne (isUnram_natCast Q q.den) hden_ne
  have hge0 : 0 ≤ uval v Q ψ hψ (algebraMap ℚ Qbar q) := hq.2.resolve_left hq_ne
  omega

private lemma rat_mem_adicCompletionIntegers_of_valGe_zero (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {q : ℚ}
    (hq : ValGe v Q ψ hψ (algebraMap ℚ Qbar q) 0) :
    ∃ x : v.adicCompletionIntegers ℚ, algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) x =
      algebraMap ℚ (v.adicCompletion ℚ) q := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hndvd : ¬ ((primesEquiv v).val ∣ q.den) := rat_valGe_zero_not_dvd_den v Q ψ hψ hq
  have hndvdZ : ¬ (((primesEquiv v).val : ℤ) ∣ (q.den : ℤ)) := fun h => hndvd (Int.natCast_dvd_natCast.mp h)
  have hden_k_ne : ((q.den : ℤ) : IsLocalRing.ResidueField R) ≠ 0 := intCast_residueField_ne_zero v hndvdZ
  have hden_unit : IsUnit ((q.den : ℕ) : R) := by
    by_contra hnu
    have hmem : ((q.den : ℕ) : R) ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h0 : IsLocalRing.residue R ((q.den : ℕ) : R) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    rw [map_natCast] at h0
    apply hden_k_ne
    simpa only [Int.cast_natCast] using h0
  obtain ⟨u, hu⟩ := hden_unit
  refine ⟨(q.num : R) * (↑u⁻¹ : R), ?_⟩
  have huK : algebraMap R K (u : R) = (q.den : K) := by rw [hu, map_natCast]
  have hdenK_ne : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have huinvK : algebraMap R K (↑u⁻¹ : R) = (q.den : K)⁻¹ := by
    apply mul_left_cancel₀ hdenK_ne
    rw [mul_inv_cancel₀ hdenK_ne, ← huK, ← map_mul, Units.mul_inv, map_one]
  rw [map_mul, map_intCast, huinvK, ← div_eq_mul_inv]
  simp [Rat.cast_def]

-- If W is minimal over R and C = ⟨1, r, s, t⟩ : VariableChange ℚ gives W' = C • W with v(a_i') ≥ i, contradiction!
private lemma not_all_high_val_of_isMinimal (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic)
    (hWm : (W.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (C : WeierstrassCurve.VariableChange ℚ) (hCu : C.u = 1)
    (ha₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₁) 1)
    (ha₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₂) 2)
    (ha₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₃) 3)
    (ha₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₄) 4)
    (ha₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₆) 6) : False := by
  let p : Nat.Primes := primesEquiv v
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have hpQ_ne : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hpQbar_ne : (p.val : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  let S : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 (p.val : ℚ) hpQ_ne, 0, 0, 0⟩
  let W₂ : WeierstrassCurve ℚ := S • (C • W)
  have hdiv_ge0 : ∀ (q : ℚ) (d : ℕ), ValGe v Q ψ hψ (algebraMap ℚ Qbar q) d →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (((p.val : ℚ)⁻¹ ^ d) * q)) 0 := by
    intro q d hq
    have hrew : algebraMap ℚ Qbar (((p.val : ℚ)⁻¹ ^ d) * q) =
        algebraMap ℚ Qbar q / (p.val : Qbar) ^ d := by
      simp only [map_mul, map_pow, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm, inv_pow]
    rw [hrew]
    refine ⟨isUnram_div hq.1 (isUnram_pow (isUnram_natCast Q p.val) d), ?_⟩
    by_cases h0 : algebraMap ℚ Qbar q = 0
    · left; simp [h0]
    · right
      have hpd_ne : (p.val : Qbar) ^ d ≠ 0 := pow_ne_zero d hpQbar_ne
      rw [uval_div v Q ψ hψ hq.1 h0 (isUnram_pow (isUnram_natCast Q p.val) d) hpd_ne,
        uval_prime_pow v Q ψ hψ d]
      have hge := hq.2.resolve_left h0
      omega
  have hW₂_int : WeierstrassCurve.IsIntegral R (W₂.baseChange K) := by
    apply WeierstrassCurve.isIntegral_of_exists_lift R
    · exact rat_mem_adicCompletionIntegers_of_valGe_zero v Q ψ hψ (by
        simpa only [W₂, S, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
          Units.val_mk0, pow_one, mul_zero, add_zero, sub_zero, zero_mul] using hdiv_ge0 (C • W).a₁ 1 ha₁)
    · exact rat_mem_adicCompletionIntegers_of_valGe_zero v Q ψ hψ (by
        simpa only [W₂, S, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
          Units.val_mk0, mul_zero, add_zero, sub_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0)] using
          hdiv_ge0 (C • W).a₂ 2 ha₂)
    · exact rat_mem_adicCompletionIntegers_of_valGe_zero v Q ψ hψ (by
        simpa only [W₂, S, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
          Units.val_mk0, mul_zero, add_zero, sub_zero, zero_mul] using hdiv_ge0 (C • W).a₃ 3 ha₃)
    · exact rat_mem_adicCompletionIntegers_of_valGe_zero v Q ψ hψ (by
        simpa only [W₂, S, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
          Units.val_mk0, mul_zero, add_zero, sub_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0)] using
          hdiv_ge0 (C • W).a₄ 4 ha₄)
    · exact rat_mem_adicCompletionIntegers_of_valGe_zero v Q ψ hψ (by
        simpa only [W₂, S, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val,
          Units.val_mk0, mul_zero, add_zero, sub_zero, zero_mul,
          zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] using
          hdiv_ge0 (C • W).a₆ 6 ha₆)
  let CK : WeierstrassCurve.VariableChange K :=
    ⟨Units.map (algebraMap ℚ K : ℚ →* K) (S * C).u,
     algebraMap ℚ K (S * C).r, algebraMap ℚ K (S * C).s, algebraMap ℚ K (S * C).t⟩
  have hCK_eq : CK • (W.baseChange K) = W₂.baseChange K := by
    have hmul : W₂ = (S * C) • W := (mul_smul S C W).symm
    rw [hmul]
    ext <;> simp only [CK, WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, Units.coe_map, Units.val_inv_eq_inv_val, MonoidHom.coe_coe,
      map_mul, map_add, map_sub, map_pow, map_inv₀, map_ofNat]
  have hCK_int : WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (CK • (W.baseChange (v.adicCompletion ℚ))) :=
    hCK_eq.symm ▸ hW₂_int
  have hmax := hWm.val_Δ_maximal.2 hCK_int
  -- Show valuation_Δ_aux R (W.baseChange K) < valuation_Δ_aux R (CK • W.baseChange K)
  have hW_int : WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ)) := inferInstance
  have hval_W : (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ)) :
      WithZero (Multiplicative ℤ)) =
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ)
        (W.baseChange (v.adicCompletion ℚ)).Δ :=
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ))
  have hval_CK : (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) (CK • (W.baseChange (v.adicCompletion ℚ))) :
      WithZero (Multiplicative ℤ)) =
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ)
        (CK • (W.baseChange (v.adicCompletion ℚ))).Δ :=
    @WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (v.adicCompletionIntegers ℚ) _ _ _ (v.adicCompletion ℚ) _ _ _
      (CK • (W.baseChange (v.adicCompletion ℚ))) hCK_int
  have hΔ_eq : (CK • (W.baseChange (v.adicCompletion ℚ))).Δ =
      ((p.val : v.adicCompletion ℚ)⁻¹ ^ 12) * (W.baseChange (v.adicCompletion ℚ)).Δ := by
    rw [WeierstrassCurve.variableChange_Δ]
    congr 1
    simp [CK, S, WeierstrassCurve.VariableChange.mul_def, hCu]
  have hWΔ_ne : (W.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    have : W.IsElliptic := hW
    rw [show (W.baseChange (v.adicCompletion ℚ)).Δ = algebraMap ℚ (v.adicCompletion ℚ) W.Δ from
      WeierstrassCurve.map_Δ W (algebraMap ℚ (v.adicCompletion ℚ))]
    exact (map_ne_zero (algebraMap ℚ (v.adicCompletion ℚ))).mpr (isUnit_iff_ne_zero.mp W.isUnit_Δ)
  let mR := IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)
  have hp_lt_one : mR.valuation (v.adicCompletion ℚ) (p.val : v.adicCompletion ℚ) < 1 := by
    rw [show (p.val : v.adicCompletion ℚ) = algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) (p.val : v.adicCompletionIntegers ℚ) from rfl,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    change (p.val : v.adicCompletionIntegers ℚ) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact natCast_prime_residueField_eq_zero v
  have hp_ne_zero : mR.valuation (v.adicCompletion ℚ) (p.val : v.adicCompletion ℚ) ≠ 0 := by
    have : CharZero (v.adicCompletion ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
    exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have hΔ_val_ne : mR.valuation (v.adicCompletion ℚ) (W.baseChange (v.adicCompletion ℚ)).Δ ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hWΔ_ne
  have hpinv_gt : (1 : WithZero (Multiplicative ℤ)) < (mR.valuation (v.adicCompletion ℚ) (p.val : v.adicCompletion ℚ))⁻¹ ^ 12 := by
    have h1 : (1 : WithZero (Multiplicative ℤ)) < (mR.valuation (v.adicCompletion ℚ) (p.val : v.adicCompletion ℚ))⁻¹ := by
      rw [one_lt_inv_iff₀]; exact ⟨zero_lt_iff.mpr hp_ne_zero, hp_lt_one⟩
    exact one_lt_pow₀ h1 (by norm_num)
  have hstrict : mR.valuation (v.adicCompletion ℚ) (W.baseChange (v.adicCompletion ℚ)).Δ <
      mR.valuation (v.adicCompletion ℚ) (CK • (W.baseChange (v.adicCompletion ℚ))).Δ := by
    rw [hΔ_eq, map_mul, map_pow, map_inv₀]
    exact lt_mul_of_one_lt_left (zero_lt_iff.mpr hΔ_val_ne) hpinv_gt
  have hle_val : (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) (CK • (W.baseChange (v.adicCompletion ℚ))) :
      WithZero (Multiplicative ℤ)) ≤
      (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ)) :
      WithZero (Multiplicative ℤ)) := by
    have h1 := hmax (show WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ)
          ((1 : WeierstrassCurve.VariableChange (v.adicCompletion ℚ)) • W.baseChange (v.adicCompletion ℚ)) ≤
        WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ) (CK • W.baseChange (v.adicCompletion ℚ)) from by
      change (WeierstrassCurve.valuation_Δ_aux (v.adicCompletionIntegers ℚ)
          ((1 : WeierstrassCurve.VariableChange (v.adicCompletion ℚ)) • W.baseChange (v.adicCompletion ℚ)) :
          WithZero (Multiplicative ℤ)) ≤ _
      rw [one_smul, hval_W, hval_CK]; exact hstrict.le)
    simpa only [one_smul] using Subtype.coe_le_coe.mpr h1
  rw [hval_W, hval_CK] at hle_val
  exact not_lt_of_ge hle_val hstrict

-- Helper: residue of a rational element with ValGe ≥ d divided by p^d lies in F_p (fixed by Frobenius)
private lemma res_rat_div_pow_frob (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (q : ℚ) (d : ℕ)
    (hq : ValGe v Q ψ hψ (algebraMap ℚ Qbar q) d) :
    ∃ u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)),
      resRel Q ψ (algebraMap ℚ Qbar q / ((primesEquiv v).val : Qbar) ^ d) u ∧
      u ^ (primesEquiv v).val = u := by
  let p : Nat.Primes := primesEquiv v
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  let q' : ℚ := q / (p.val : ℚ) ^ d
  have hq'_eq : algebraMap ℚ Qbar q' = algebraMap ℚ Qbar q / (p.val : Qbar) ^ d := by
    simp only [q', map_div₀, map_pow, map_natCast]
  have hq'_ge0 : ValGe v Q ψ hψ (algebraMap ℚ Qbar q') 0 := by
    rw [hq'_eq]
    refine ⟨isUnram_div hq.1 (isUnram_pow (isUnram_natCast Q p.val) d), ?_⟩
    by_cases h0 : algebraMap ℚ Qbar q = 0
    · left; simp [h0]
    · right
      have hpd_ne : (p.val : Qbar) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr p.2.ne_zero)
      rw [uval_div v Q ψ hψ hq.1 h0 (isUnram_pow (isUnram_natCast Q p.val) d) hpd_ne,
        uval_prime_pow v Q ψ hψ d]
      have hge := hq.2.resolve_left h0
      omega
  have hndvd : ¬ (p.val ∣ q'.den) := rat_valGe_zero_not_dvd_den v Q ψ hψ hq'_ge0
  have hndvdZ : ¬ ((p.val : ℤ) ∣ (q'.den : ℤ)) := fun h => hndvd (Int.natCast_dvd_natCast.mp h)
  let uk : k := (q'.num : k) / (q'.den : k)
  have hden_k_ne : ((q'.den : ℤ) : k) ≠ 0 := intCast_residueField_ne_zero v hndvdZ
  have hcres : ∃ a b : ℤ, ¬ ((p.val : ℤ) ∣ b) ∧ (b : ℚ) * q' = a ∧ (a : k) = (b : k) * uk := by
    refine ⟨q'.num, (q'.den : ℤ), hndvdZ, ?_, ?_⟩
    · have : (q'.den : ℚ) * q' = q'.num := by
        rw [mul_comm, Rat.mul_den_eq_num]
      simpa only [Int.cast_natCast] using this
    · have hden_k_ne' : (q'.den : k) ≠ 0 := by simpa only [Int.cast_natCast] using hden_k_ne
      dsimp only [uk]; rw [Int.cast_natCast, mul_div_cancel₀ _ hden_k_ne']
  refine ⟨algebraMap k kbar uk, ?_, ?_⟩
  · rw [← hq'_eq]; exact res_of_cres v Q ψ hψ hcres
  · rw [← map_pow, frob_residueField v uk]

-- Helper: ValGe x (d + 1) iff resRel (x / p^d) 0 (for unramified x)
private lemma valGe_succ_iff_div_res_zero (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x : Qbar} (hx : IsUnram Q x) (d : ℕ) :
    ValGe v Q ψ hψ x (d + 1) ↔
      resRel Q ψ (x / ((primesEquiv v).val : Qbar) ^ d) 0 := by
  let p : Nat.Primes := primesEquiv v
  have hp_ne : (p.val : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hpd_ne : (p.val : Qbar) ^ d ≠ 0 := pow_ne_zero d hp_ne
  have hdiv_u : IsUnram Q (x / (p.val : Qbar) ^ d) := isUnram_div hx (isUnram_pow (isUnram_natCast Q p.val) d)
  rw [← valGe_one_iff_res_zero v Q ψ hψ hdiv_u]
  constructor
  · intro h
    refine ⟨hdiv_u, ?_⟩
    by_cases hx0 : x = 0
    · left; simp [hx0]
    · right
      rw [uval_div v Q ψ hψ hx hx0 (isUnram_pow (isUnram_natCast Q p.val) d) hpd_ne,
        uval_prime_pow v Q ψ hψ d]
      have hge := h.2.resolve_left hx0
      omega
  · intro h
    refine ⟨hx, ?_⟩
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hd0 : x / (p.val : Qbar) ^ d ≠ 0 := div_ne_zero hx0 hpd_ne
      have hge := h.2.resolve_left hd0
      rw [uval_div v Q ψ hψ hx hx0 (isUnram_pow (isUnram_natCast Q p.val) d) hpd_ne,
        uval_prime_pow v Q ψ hψ d] at hge
      omega

-- Helper: any x with ValGe x d has a residue u for x / p^d
private lemma exists_res_div_pow (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {x : Qbar} {d : ℕ} (hx : ValGe v Q ψ hψ x d) :
    ∃ u : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)),
      resRel Q ψ (x / ((primesEquiv v).val : Qbar) ^ d) u := by
  let p : Nat.Primes := primesEquiv v
  have hpd_ne : (p.val : Qbar) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have hdiv_u : IsUnram Q (x / (p.val : Qbar) ^ d) := isUnram_div hx.1 (isUnram_pow (isUnram_natCast Q p.val) d)
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, zero_div]; exact res_zero hψ⟩
  · have hdiv_ne : x / (p.val : Qbar) ^ d ≠ 0 := div_ne_zero hx0 hpd_ne
    have hge0 : 0 ≤ uval v Q ψ hψ (x / (p.val : Qbar) ^ d) := by
      rw [uval_div v Q ψ hψ hx.1 hx0 (isUnram_pow (isUnram_natCast Q p.val) d) hpd_ne,
        uval_prime_pow v Q ψ hψ d]
      have := hx.2.resolve_left hx0; omega
    obtain ⟨u0, hu0_ne, hres0⟩ := uval_spec v Q ψ hψ hdiv_u hdiv_ne
    let m : ℕ := (uval v Q ψ hψ (x / (p.val : Qbar) ^ d)).toNat
    have hm_eq : (m : ℤ) = uval v Q ψ hψ (x / (p.val : Qbar) ^ d) := Int.toNat_of_nonneg hge0
    rw [← hm_eq] at hres0
    have hpm : resRel Q ψ ((p.val : Qbar) ^ m) (((p.val : ℕ) : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ^ m) :=
      res_pow hψ (res_natCast hψ p.val) m
    have hprod := res_mul hψ hres0 hpm
    have hsimp : (x / (p.val : Qbar) ^ d) / (p.val : Qbar) ^ (m : ℤ) * (p.val : Qbar) ^ m =
        x / (p.val : Qbar) ^ d := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero m (Nat.cast_ne_zero.mpr p.2.ne_zero))]
    rw [hsimp] at hprod
    exact ⟨_, hprod⟩

/- ### Section 6: Universal additive chord equations on shifted curve `W' = C • W` -/

private lemma shifted_weierstrass_eq {F : Type*} [CommRing F] (W : WeierstrassCurve F)
    (R S T x y : F) :
    let W' : WeierstrassCurve F := (WeierstrassCurve.VariableChange.mk 1 R S T) • W
    let x' := x - R
    let y' := y - S * (x - R) - T
    (y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ↔
    (y' ^ 2 + W'.a₁ * x' * y' + W'.a₃ * y' = x' ^ 3 + W'.a₂ * x' ^ 2 + W'.a₄ * x' + W'.a₆) := by
  simp only [WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
  constructor <;> intro h <;> linear_combination h

private lemma additive_chord_eqs
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ)
    (C : WeierstrassCurve.VariableChange ℚ) (hCu : C.u = 1)
    (hW'a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₁) 1)
    (hW'a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₂) 1)
    (_hW'a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₃) 1)
    (hWa₁ : ValGe v Q ψ hψ (W.baseChange Qbar).a₁ 0)
    (hWa₂ : ValGe v Q ψ hψ (W.baseChange Qbar).a₂ 0)
    (hWa₃ : ValGe v Q ψ hψ (W.baseChange Qbar).a₃ 0)
    (hWa₄ : ValGe v Q ψ hψ (W.baseChange Qbar).a₄ 0)
    (P₁ P₂ : (W.toAffine.baseChange Qbar).Point) (hPne : P₁ ≠ P₂)
    (x₁ y₁ : Qbar) (h₁ : (W.toAffine.baseChange Qbar).Nonsingular x₁ y₁)
    (hP₁ : P₁ = Affine.Point.some x₁ y₁ h₁)
    (x₂ y₂ : Qbar) (h₂ : (W.toAffine.baseChange Qbar).Nonsingular x₂ y₂)
    (hP₂ : P₂ = Affine.Point.some x₂ y₂ h₂)
    (x₃ y₃ : Qbar) (h₃ : (W.toAffine.baseChange Qbar).Nonsingular x₃ y₃)
    (hP₃ : P₁ - P₂ = Affine.Point.some x₃ y₃ h₃)
    (hx₁' : ValGe v Q ψ hψ (x₁ - algebraMap ℚ Qbar C.r) 1)
    (hy₁' : ValGe v Q ψ hψ (y₁ - algebraMap ℚ Qbar C.s * (x₁ - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 1)
    (hx₂' : ValGe v Q ψ hψ (x₂ - algebraMap ℚ Qbar C.r) 1)
    (hy₂' : ValGe v Q ψ hψ (y₂ - algebraMap ℚ Qbar C.s * (x₂ - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 1)
    (hx₃' : ValGe v Q ψ hψ (x₃ - algebraMap ℚ Qbar C.r) 1) :
    let W'Q := (C • W).baseChange Qbar
    let x₁' := x₁ - algebraMap ℚ Qbar C.r
    let y₁' := y₁ - algebraMap ℚ Qbar C.s * x₁' - algebraMap ℚ Qbar C.t
    let x₂' := x₂ - algebraMap ℚ Qbar C.r
    let y₂' := y₂ - algebraMap ℚ Qbar C.s * x₂' - algebraMap ℚ Qbar C.t
    let x₃' := x₃ - algebraMap ℚ Qbar C.r
    ∃ lam' : Qbar,
      ValGe v Q ψ hψ lam' 1 ∧
      x₃' = lam' ^ 2 + W'Q.a₁ * lam' - W'Q.a₂ - x₁' - x₂' ∧
      y₁' + y₂' + W'Q.a₁ * x₂' + W'Q.a₃ = lam' * (x₁' - x₂') ∧
      x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'Q.a₂ * (x₁' + x₂') + W'Q.a₄ - W'Q.a₁ * y₁' = lam' * (y₁' - y₂') := by
  let Rq := algebraMap ℚ Qbar C.r
  let Sq := algebraMap ℚ Qbar C.s
  let Tq := algebraMap ℚ Qbar C.t
  let W'Q := (C • W).baseChange Qbar
  let WQ := W.baseChange Qbar
  set x₁' := x₁ - Rq
  set y₁' := y₁ - Sq * x₁' - Tq
  set x₂' := x₂ - Rq
  set y₂' := y₂ - Sq * x₂' - Tq
  set x₃' := x₃ - Rq
  have hP₂_neg : -P₂ = Affine.Point.some x₂ ((W.toAffine.baseChange Qbar).negY x₂ y₂)
      ((Affine.nonsingular_neg ..).mpr h₂) := by rw [hP₂]; rfl
  set y₂n := (W.toAffine.baseChange Qbar).negY x₂ y₂
  have hxy_nneg : ¬(x₁ = x₂ ∧ y₁ = (W.toAffine.baseChange Qbar).negY x₂ y₂n) := by
    rintro ⟨hx12, hy12⟩
    rw [Affine.negY_negY] at hy12
    apply hPne; rw [hP₁, hP₂]; congr 1
  let lam := (W.toAffine.baseChange Qbar).slope x₁ x₂ y₁ y₂n
  have hsub_eq : P₁ - P₂ = Affine.Point.some
      ((W.toAffine.baseChange Qbar).addX x₁ x₂ lam)
      ((W.toAffine.baseChange Qbar).addY x₁ x₂ y₁ lam)
      (Affine.nonsingular_add h₁ ((Affine.nonsingular_neg ..).mpr h₂) hxy_nneg) := by
    rw [sub_eq_add_neg, hP₁, hP₂_neg]
    exact Affine.Point.add_some hxy_nneg
  rw [hsub_eq] at hP₃
  have hx₃_eq : x₃ = (W.toAffine.baseChange Qbar).addX x₁ x₂ lam := (Affine.Point.some.inj hP₃).1.symm
  have hslope1 : lam * (x₁ - x₂) = y₁ - y₂n :=
    slope_mul_sub_x (W.toAffine.baseChange Qbar) h₁.left ((Affine.nonsingular_neg ..).mpr h₂).left hxy_nneg
  have hslope2 : lam * (y₁ + y₂n + WQ.a₁ * x₂ + WQ.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + WQ.a₂ * (x₁ + x₂) + WQ.a₄ - WQ.a₁ * y₁ :=
    slope_mul_sum_y (W.toAffine.baseChange Qbar) h₁.left ((Affine.nonsingular_neg ..).mpr h₂).left hxy_nneg
  -- Unramifiedness of x₁, y₁, x₂, y₂, y₂n, lam
  have hRq_u : IsUnram Q Rq := isUnram_algebraMap Q C.r
  have hSq_u : IsUnram Q Sq := isUnram_algebraMap Q C.s
  have hTq_u : IsUnram Q Tq := isUnram_algebraMap Q C.t
  have hx₁_u : IsUnram Q x₁ := by
    have : x₁ = x₁' + Rq := by simp [x₁']
    rw [this]; exact isUnram_add hx₁'.1 hRq_u
  have hy₁_u : IsUnram Q y₁ := by
    have : y₁ = y₁' + Sq * x₁' + Tq := by simp [y₁']; ring
    rw [this]; exact isUnram_add (isUnram_add hy₁'.1 (isUnram_mul hSq_u hx₁'.1)) hTq_u
  have hx₂_u : IsUnram Q x₂ := by
    have : x₂ = x₂' + Rq := by simp [x₂']
    rw [this]; exact isUnram_add hx₂'.1 hRq_u
  have hy₂_u : IsUnram Q y₂ := by
    have : y₂ = y₂' + Sq * x₂' + Tq := by simp [y₂']; ring
    rw [this]; exact isUnram_add (isUnram_add hy₂'.1 (isUnram_mul hSq_u hx₂'.1)) hTq_u
  have hy₂n_u : IsUnram Q y₂n := by
    dsimp only [y₂n, Affine.negY]
    exact isUnram_sub (isUnram_sub (isUnram_neg hy₂_u) (isUnram_mul hWa₁.1 hx₂_u)) hWa₃.1
  have hlam_u : IsUnram Q lam := by
    dsimp only [lam]
    by_cases hx12 : x₁ = x₂
    · have hy12 : y₁ ≠ (W.toAffine.baseChange Qbar).negY x₂ y₂n := fun h => hxy_nneg ⟨hx12, h⟩
      rw [Affine.slope_of_Y_ne hx12 hy12]
      refine isUnram_div ?_ ?_
      · exact isUnram_sub (isUnram_add (isUnram_add
          (isUnram_mul (isUnram_natCast Q 3) (isUnram_pow hx₁_u 2))
          (isUnram_mul (isUnram_mul (isUnram_natCast Q 2) hWa₂.1) hx₁_u)) hWa₄.1)
          (isUnram_mul hWa₁.1 hy₁_u)
      · exact isUnram_sub hy₁_u (by
          dsimp only [Affine.negY]
          exact isUnram_sub (isUnram_sub (isUnram_neg hy₁_u) (isUnram_mul hWa₁.1 hx₁_u)) hWa₃.1)
    · rw [Affine.slope_of_X_ne hx12]
      exact isUnram_div (isUnram_sub hy₁_u hy₂n_u) (isUnram_sub hx₁_u hx₂_u)
  let lam' : Qbar := lam - Sq
  have hlam'_u : IsUnram Q lam' := isUnram_sub hlam_u hSq_u
  -- Express W'Q coefficients via WQ and Rq, Sq, Tq
  have ha₁_def : W'Q.a₁ = WQ.a₁ + 2 * Sq := by
    simp [W'Q, WQ, Sq, WeierstrassCurve.variableChange_def, hCu]
  have ha₂_def : W'Q.a₂ = WQ.a₂ - Sq * WQ.a₁ + 3 * Rq - Sq ^ 2 := by
    simp [W'Q, WQ, Rq, Sq, WeierstrassCurve.variableChange_def, hCu]
  have ha₃_def : W'Q.a₃ = WQ.a₃ + Rq * WQ.a₁ + 2 * Tq := by
    simp [W'Q, WQ, Rq, Tq, WeierstrassCurve.variableChange_def, hCu]
  have ha₄_def : W'Q.a₄ = WQ.a₄ - Sq * WQ.a₃ + 2 * Rq * WQ.a₂ - (Tq + Rq * Sq) * WQ.a₁ +
      3 * Rq ^ 2 - 2 * Sq * Tq := by
    simp [W'Q, WQ, Rq, Sq, Tq, WeierstrassCurve.variableChange_def, hCu]
  have hx₃'_eq : x₃' = lam' ^ 2 + W'Q.a₁ * lam' - W'Q.a₂ - x₁' - x₂' := by
    dsimp only [x₃', x₁', x₂', lam']
    rw [hx₃_eq, ha₁_def, ha₂_def]
    dsimp only [Affine.addX]
    ring
  have hEq1 : y₁' + y₂' + W'Q.a₁ * x₂' + W'Q.a₃ = lam' * (x₁' - x₂') := by
    dsimp only [x₁', y₁', x₂', y₂', lam']
    rw [ha₁_def, ha₃_def]
    have hyn : y₂n = -y₂ - WQ.a₁ * x₂ - WQ.a₃ := rfl
    rw [hyn] at hslope1
    linear_combination -hslope1
  have hEq2 : x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'Q.a₂ * (x₁' + x₂') + W'Q.a₄ - W'Q.a₁ * y₁' =
      lam' * (y₁' - y₂') := by
    dsimp only [x₁', y₁', x₂', y₂', lam']
    rw [ha₁_def, ha₂_def, ha₄_def]
    have hyn : y₂n = -y₂ - WQ.a₁ * x₂ - WQ.a₃ := rfl
    rw [hyn] at hslope1 hslope2
    linear_combination -hslope2 + Sq * hslope1
  have hlam'_quad : ValGe v Q ψ hψ (lam' ^ 2 + W'Q.a₁ * lam' - W'Q.a₂) 1 := by
    have : lam' ^ 2 + W'Q.a₁ * lam' - W'Q.a₂ = x₃' + x₁' + x₂' := by linear_combination -hx₃'_eq
    rw [this]; exact valGe_add (valGe_add hx₃' hx₁') hx₂'
  have hlam'_ge1 : ValGe v Q ψ hψ lam' 1 := by
    refine ⟨hlam'_u, ?_⟩
    by_cases h0 : lam' = 0
    · exact Or.inl h0
    · right
      by_contra hlt
      push Not at hlt
      have hlam2_ne : lam' ^ 2 ≠ 0 := pow_ne_zero 2 h0
      have hlam2_v : uval v Q ψ hψ (lam' ^ 2) = 2 * uval v Q ψ hψ lam' := by
        rw [sq, uval_mul v Q ψ hψ hlam'_u h0 hlam'_u h0]; omega
      have hrest : ValGe v Q ψ hψ (W'Q.a₁ * lam' - W'Q.a₂) (2 * uval v Q ψ hψ lam' + 1) := by
        have ht1 : ValGe v Q ψ hψ (W'Q.a₁ * lam') (1 + uval v Q ψ hψ lam') :=
          valGe_mul hW'a₁ ⟨hlam'_u, Or.inr le_rfl⟩
        exact valGe_sub (valGe_mono ht1 (by omega)) (valGe_mono hW'a₂ (by omega))
      have hsum := uval_add_eq_of_lt (isUnram_pow hlam'_u 2) hlam2_ne (by rw [hlam2_v]; exact hrest)
      have hrew : lam' ^ 2 + (W'Q.a₁ * lam' - W'Q.a₂) = lam' ^ 2 + W'Q.a₁ * lam' - W'Q.a₂ := by ring
      rw [hrew] at hsum
      have hge1 := hlam'_quad.2.resolve_left hsum.1
      rw [hsum.2, hlam2_v] at hge1
      omega
  exact ⟨lam', hlam'_ge1, hx₃'_eq, hEq1, hEq2⟩

/- ### Section 7: 4-point additive pigeonhole across all 8 Kodaira types (`II..II*`) and main proof -/

-- Helper: Type IV / IV* contradiction when b₆ = a₃² + 4 a₆ has exact valuation 2*d (d = 1 or d = 2)
private lemma additive_type_IV_contra
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ) (hCu : C.u = 1)
    (d : ℕ) (hd : d = 1 ∨ d = 2)
    (hW'a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₁) 1)
    (hW'a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₂) d)
    (hW'a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₃) d)
    (hW'a₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₄) (d + 1))
    (hW'a₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₆) (2 * d))
    (hb₆_ndiv : ¬ ValGe v Q ψ hψ (algebraMap ℚ Qbar ((C • W).a₃ ^ 2 + 4 * (C • W).a₆)) (2 * d + 1))
    (hWa₁ : ValGe v Q ψ hψ (W.baseChange Qbar).a₁ 0)
    (hWa₂ : ValGe v Q ψ hψ (W.baseChange Qbar).a₂ 0)
    (hWa₃ : ValGe v Q ψ hψ (W.baseChange Qbar).a₃ 0)
    (hWa₄ : ValGe v Q ψ hψ (W.baseChange Qbar).a₄ 0)
    (P₁ P₂ P₃ : (W.toAffine.baseChange Qbar).Point)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃)
    (x₁ y₁ : Qbar) (h₁ : (W.toAffine.baseChange Qbar).Nonsingular x₁ y₁) (hP₁ : P₁ = Affine.Point.some x₁ y₁ h₁)
    (x₂ y₂ : Qbar) (h₂ : (W.toAffine.baseChange Qbar).Nonsingular x₂ y₂) (hP₂ : P₂ = Affine.Point.some x₂ y₂ h₂)
    (x₃ y₃ : Qbar) (h₃ : (W.toAffine.baseChange Qbar).Nonsingular x₃ y₃) (hP₃ : P₃ = Affine.Point.some x₃ y₃ h₃)
    (hx₁ : ValGe v Q ψ hψ (x₁ - algebraMap ℚ Qbar C.r) d)
    (hy₁ : ValGe v Q ψ hψ (y₁ - algebraMap ℚ Qbar C.s * (x₁ - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) d)
    (hx₂ : ValGe v Q ψ hψ (x₂ - algebraMap ℚ Qbar C.r) d)
    (hy₂ : ValGe v Q ψ hψ (y₂ - algebraMap ℚ Qbar C.s * (x₂ - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) d)
    (hx₃ : ValGe v Q ψ hψ (x₃ - algebraMap ℚ Qbar C.r) d)
    (hy₃ : ValGe v Q ψ hψ (y₃ - algebraMap ℚ Qbar C.s * (x₃ - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) d)
    (hs12 : ∃ x y h, P₁ - P₂ = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1)
    (hs13 : ∃ x y h, P₁ - P₃ = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1)
    (hs23 : ∃ x y h, P₂ - P₃ = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1) :
    False := by
  let p : Nat.Primes := primesEquiv v
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  let W'Q := (C • W).baseChange Qbar
  have hp_ne : (p.val : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hpd_ne : (p.val : Qbar) ^ d ≠ 0 := pow_ne_zero d hp_ne
  obtain ⟨a3_bar, ha3_res, _⟩ := res_rat_div_pow_frob v Q ψ hψ (C • W).a₃ d hW'a₃
  obtain ⟨a6_bar, ha6_res, _⟩ := res_rat_div_pow_frob v Q ψ hψ (C • W).a₆ (2 * d) hW'a₆
  have hdisc_ne : a3_bar ^ 2 + 4 * a6_bar ≠ 0 := by
    intro h0
    apply hb₆_ndiv
    have hb6_u : IsUnram Q (algebraMap ℚ Qbar ((C • W).a₃ ^ 2 + 4 * (C • W).a₆)) := isUnram_algebraMap Q _
    rw [show (2 * (d : ℤ) + 1) = ((2 * d : ℕ) : ℤ) + 1 by push_cast; ring,
      valGe_succ_iff_div_res_zero v Q ψ hψ hb6_u (2 * d)]
    have hsplit : algebraMap ℚ Qbar ((C • W).a₃ ^ 2 + 4 * (C • W).a₆) / (p.val : Qbar) ^ (2 * d) =
        (algebraMap ℚ Qbar (C • W).a₃ / (p.val : Qbar) ^ d) ^ 2 +
        4 * (algebraMap ℚ Qbar (C • W).a₆ / (p.val : Qbar) ^ (2 * d)) := by
      simp only [map_add, map_pow, map_mul, map_ofNat]
      rw [div_pow, ← pow_mul, mul_comm d 2]; field_simp [hp_ne]
    rw [hsplit, ← h0]
    exact res_add hψ (res_pow hψ ha3_res 2)
      (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 4) ha6_res)
  -- Helper: any point (x, y) with ValGe x' d and ValGe y' d has residue r of y'/p^d solving r^2 + a3_bar * r - a6_bar = 0
  have hquad_root : ∀ (x y : Qbar) (hns : (W.toAffine.baseChange Qbar).Nonsingular x y)
      (hx : ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) d)
      (hy : ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) d),
      ∃ r : kbar,
        resRel Q ψ ((y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) / (p.val : Qbar) ^ d) r ∧
        r ^ 2 + a3_bar * r - a6_bar = 0 := by
    intro x y hns hx hy
    set x' := x - algebraMap ℚ Qbar C.r
    set y' := y - algebraMap ℚ Qbar C.s * x' - algebraMap ℚ Qbar C.t
    obtain ⟨r, hr_res⟩ := exists_res_div_pow v Q ψ hψ hy
    refine ⟨r, hr_res, ?_⟩
    have hweq : y' ^ 2 + W'Q.a₁ * x' * y' + W'Q.a₃ * y' =
        x' ^ 3 + W'Q.a₂ * x' ^ 2 + W'Q.a₄ * x' + W'Q.a₆ := by
      have h0 := hns.left; rw [Affine.equation_iff] at h0
      have hCeq : C = WeierstrassCurve.VariableChange.mk 1 C.r C.s C.t := by
        cases C; simp only at hCu; subst hCu; rfl
      have h1 := (shifted_weierstrass_eq (W.baseChange Qbar) (algebraMap ℚ Qbar C.r)
        (algebraMap ℚ Qbar C.s) (algebraMap ℚ Qbar C.t) x y).mp h0
      have hW'eq : W'Q = WeierstrassCurve.VariableChange.mk 1 (algebraMap ℚ Qbar C.r)
          (algebraMap ℚ Qbar C.s) (algebraMap ℚ Qbar C.t) • (W.baseChange Qbar) := by
        conv_lhs => dsimp only [W'Q]; rw [hCeq]
        ext <;> simp [WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      rw [hW'eq]; exact h1
    have hpoly : y' ^ 2 + W'Q.a₃ * y' - W'Q.a₆ = x' ^ 3 + W'Q.a₂ * x' ^ 2 + W'Q.a₄ * x' - W'Q.a₁ * x' * y' := by
      linear_combination hweq
    have hrhs_ge : ValGe v Q ψ hψ (x' ^ 3 + W'Q.a₂ * x' ^ 2 + W'Q.a₄ * x' - W'Q.a₁ * x' * y') (2 * d + 1) := by
      have ht1 : ValGe v Q ψ hψ (x' ^ 3) (2 * d + 1) := valGe_mono (valGe_pow hx 3) (by omega)
      have ht2 : ValGe v Q ψ hψ (W'Q.a₂ * x' ^ 2) (2 * d + 1) :=
        valGe_mono (valGe_mul hW'a₂ (valGe_pow hx 2)) (by omega)
      have ht3 : ValGe v Q ψ hψ (W'Q.a₄ * x') (2 * d + 1) := valGe_mono (valGe_mul hW'a₄ hx) (by omega)
      have ht4 : ValGe v Q ψ hψ (W'Q.a₁ * x' * y') (2 * d + 1) :=
        valGe_mono (valGe_mul (valGe_mul hW'a₁ hx) hy) (by omega)
      exact valGe_sub (valGe_add (valGe_add ht1 ht2) ht3) ht4
    have hrhs_res0 : resRel Q ψ ((y' ^ 2 + W'Q.a₃ * y' - W'Q.a₆) / (p.val : Qbar) ^ (2 * d)) 0 := by
      rw [hpoly]
      exact (valGe_succ_iff_div_res_zero v Q ψ hψ hrhs_ge.1 (2 * d)).mp hrhs_ge
    have hsplit : (y' ^ 2 + W'Q.a₃ * y' - W'Q.a₆) / (p.val : Qbar) ^ (2 * d) =
        (y' / (p.val : Qbar) ^ d) ^ 2 + (W'Q.a₃ / (p.val : Qbar) ^ d) * (y' / (p.val : Qbar) ^ d) -
        (W'Q.a₆ / (p.val : Qbar) ^ (2 * d)) := by
      rw [show (p.val : Qbar) ^ (2 * d) = ((p.val : Qbar) ^ d) ^ 2 by rw [mul_comm, pow_mul]]
      field_simp [hpd_ne]
    rw [hsplit] at hrhs_res0
    have hlhs_res : resRel Q ψ ((y' / (p.val : Qbar) ^ d) ^ 2 +
        (W'Q.a₃ / (p.val : Qbar) ^ d) * (y' / (p.val : Qbar) ^ d) -
        (W'Q.a₆ / (p.val : Qbar) ^ (2 * d))) (r ^ 2 + a3_bar * r - a6_bar) :=
      res_sub hψ (res_add hψ (res_pow hψ hr_res 2) (res_mul hψ ha3_res hr_res)) ha6_res
    exact res_unique hψ hlhs_res hrhs_res0
  -- Helper: two points with the SAME quadratic root r cannot have singular difference!
  have hsame_root_contra : ∀ (P A : (W.toAffine.baseChange Qbar).Point) (hPA : P ≠ A)
      (xP yP : Qbar) (hP : (W.toAffine.baseChange Qbar).Nonsingular xP yP) (hPe : P = Affine.Point.some xP yP hP)
      (xA yA : Qbar) (hA : (W.toAffine.baseChange Qbar).Nonsingular xA yA) (hAe : A = Affine.Point.some xA yA hA)
      (hxP : ValGe v Q ψ hψ (xP - algebraMap ℚ Qbar C.r) d)
      (hyP : ValGe v Q ψ hψ (yP - algebraMap ℚ Qbar C.s * (xP - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) d)
      (hxA : ValGe v Q ψ hψ (xA - algebraMap ℚ Qbar C.r) d)
      (hyA : ValGe v Q ψ hψ (yA - algebraMap ℚ Qbar C.s * (xA - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) d)
      (r : kbar)
      (hrP : resRel Q ψ ((yP - algebraMap ℚ Qbar C.s * (xP - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) / (p.val : Qbar) ^ d) r)
      (hrA : resRel Q ψ ((yA - algebraMap ℚ Qbar C.s * (xA - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) / (p.val : Qbar) ^ d) r)
      (hreq : r ^ 2 + a3_bar * r - a6_bar = 0)
      (hsPA : ∃ x y h, P - A = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1),
      False := by
    intro P A hPA xP yP hP hPe xA yA hA hAe hxP hyP hxA hyA r hrP hrA hreq ⟨xD, yD, hD, hDe, hxD⟩
    have hd1 : 1 ≤ (d : ℤ) := by omega
    obtain ⟨lam', hlam', _, hEq1, _⟩ := additive_chord_eqs v Q ψ hψ W C hCu hW'a₁
      (valGe_mono hW'a₂ hd1) (valGe_mono hW'a₃ hd1) hWa₁ hWa₂ hWa₃ hWa₄
      P A hPA xP yP hP hPe xA yA hA hAe xD yD hD hDe
      (valGe_mono hxP hd1) (valGe_mono hyP hd1) (valGe_mono hxA hd1) (valGe_mono hyA hd1) hxD
    -- Eq1: yP' + yA' + W'Q.a₁ * xA' + W'Q.a₃ = lam' * (xP' - xA') has ValGe ≥ d + 1
    set xP' := xP - algebraMap ℚ Qbar C.r
    set yP' := yP - algebraMap ℚ Qbar C.s * xP' - algebraMap ℚ Qbar C.t
    set xA' := xA - algebraMap ℚ Qbar C.r
    set yA' := yA - algebraMap ℚ Qbar C.s * xA' - algebraMap ℚ Qbar C.t
    have hsum_ge : ValGe v Q ψ hψ (yP' + yA' + W'Q.a₃) (d + 1) := by
      have : yP' + yA' + W'Q.a₃ = lam' * (xP' - xA') - W'Q.a₁ * xA' := by linear_combination hEq1
      rw [this]
      exact valGe_sub (valGe_mono (valGe_mul hlam' (valGe_sub hxP hxA)) (by omega))
        (valGe_mono (valGe_mul hW'a₁ hxA) (by omega))
    have hsum_res0 : resRel Q ψ ((yP' + yA' + W'Q.a₃) / (p.val : Qbar) ^ d) 0 :=
      (valGe_succ_iff_div_res_zero v Q ψ hψ hsum_ge.1 d).mp hsum_ge
    have hsplit : (yP' + yA' + W'Q.a₃) / (p.val : Qbar) ^ d =
        yP' / (p.val : Qbar) ^ d + yA' / (p.val : Qbar) ^ d + W'Q.a₃ / (p.val : Qbar) ^ d := by
      ring
    rw [hsplit] at hsum_res0
    have hlhs := res_add hψ (res_add hψ hrP hrA) ha3_res
    have hder0 : r + r + a3_bar = 0 := res_unique hψ hlhs hsum_res0
    apply hdisc_ne
    have : a3_bar ^ 2 + 4 * a6_bar = (r + r + a3_bar) ^ 2 - 4 * (r ^ 2 + a3_bar * r - a6_bar) := by ring
    rw [this, hder0, hreq]; ring
  obtain ⟨r₁, hr₁, hreq₁⟩ := hquad_root x₁ y₁ h₁ hx₁ hy₁
  obtain ⟨r₂, hr₂, hreq₂⟩ := hquad_root x₂ y₂ h₂ hx₂ hy₂
  obtain ⟨r₃, hr₃, hreq₃⟩ := hquad_root x₃ y₃ h₃ hx₃ hy₃
  -- A quadratic over a field has at most 2 roots, so two of r₁, r₂, r₃ are equal!
  by_cases h12r : r₁ = r₂
  · rw [← h12r] at hr₂
    exact hsame_root_contra P₁ P₂ h12 x₁ y₁ h₁ hP₁ x₂ y₂ h₂ hP₂ hx₁ hy₁ hx₂ hy₂ r₁ hr₁ hr₂ hreq₁ hs12
  · by_cases h13r : r₁ = r₃
    · rw [← h13r] at hr₃
      exact hsame_root_contra P₁ P₃ h13 x₁ y₁ h₁ hP₁ x₃ y₃ h₃ hP₃ hx₁ hy₁ hx₃ hy₃ r₁ hr₁ hr₃ hreq₁ hs13
    · have h23r : r₂ = r₃ := by
        have hfac12 : (r₁ - r₂) * (r₁ + r₂ + a3_bar) = 0 := by linear_combination hreq₁ - hreq₂
        have hfac13 : (r₁ - r₃) * (r₁ + r₃ + a3_bar) = 0 := by linear_combination hreq₁ - hreq₃
        have hs12_0 : r₁ + r₂ + a3_bar = 0 := (mul_eq_zero.mp hfac12).resolve_left (sub_ne_zero.mpr h12r)
        have hs13_0 : r₁ + r₃ + a3_bar = 0 := (mul_eq_zero.mp hfac13).resolve_left (sub_ne_zero.mpr h13r)
        linear_combination hs12_0 - hs13_0
      rw [← h23r] at hr₃
      exact hsame_root_contra P₂ P₃ h23 x₂ y₂ h₂ hP₂ x₃ y₃ h₃ hP₃ hx₂ hy₂ hx₃ hy₃ r₂ hr₂ hr₃ hreq₂ hs23

-- Helper: two points with same simple root α of P_3(T) = T^3 + (a₂/p) T^2 + (a₄/p^2) T + (a₆/p^3) cannot have singular difference!
private lemma additive_cubic_simple_root_contra
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ) (hCu : C.u = 1)
    (hW'a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₁) 1)
    (hW'a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₂) 1)
    (hW'a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₃) 2)
    (_hW'a₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₄) 2)
    (hWa₁ : ValGe v Q ψ hψ (W.baseChange Qbar).a₁ 0)
    (hWa₂ : ValGe v Q ψ hψ (W.baseChange Qbar).a₂ 0)
    (hWa₃ : ValGe v Q ψ hψ (W.baseChange Qbar).a₃ 0)
    (hWa₄ : ValGe v Q ψ hψ (W.baseChange Qbar).a₄ 0)
    (b₂ b₄ : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hb₂_res : resRel Q ψ (algebraMap ℚ Qbar (C • W).a₂ / ((primesEquiv v).val : Qbar)) b₂)
    (hb₄_res : resRel Q ψ (algebraMap ℚ Qbar (C • W).a₄ / ((primesEquiv v).val : Qbar) ^ 2) b₄)
    (P₁ P₂ : (W.toAffine.baseChange Qbar).Point) (h12 : P₁ ≠ P₂)
    (x₁ y₁ : Qbar) (h₁ : (W.toAffine.baseChange Qbar).Nonsingular x₁ y₁) (hP₁ : P₁ = Affine.Point.some x₁ y₁ h₁)
    (x₂ y₂ : Qbar) (h₂ : (W.toAffine.baseChange Qbar).Nonsingular x₂ y₂) (hP₂ : P₂ = Affine.Point.some x₂ y₂ h₂)
    (hx₁ : ValGe v Q ψ hψ (x₁ - algebraMap ℚ Qbar C.r) 1)
    (hy₁ : ValGe v Q ψ hψ (y₁ - algebraMap ℚ Qbar C.s * (x₁ - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 2)
    (hx₂ : ValGe v Q ψ hψ (x₂ - algebraMap ℚ Qbar C.r) 1)
    (hy₂ : ValGe v Q ψ hψ (y₂ - algebraMap ℚ Qbar C.s * (x₂ - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 2)
    (α : AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hα₁ : resRel Q ψ ((x₁ - algebraMap ℚ Qbar C.r) / ((primesEquiv v).val : Qbar)) α)
    (hα₂ : resRel Q ψ ((x₂ - algebraMap ℚ Qbar C.r) / ((primesEquiv v).val : Qbar)) α)
    (hder_ne : 3 * α ^ 2 + 2 * b₂ * α + b₄ ≠ 0)
    (hs12 : ∃ x y h, P₁ - P₂ = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1) :
    False := by
  let p : Nat.Primes := primesEquiv v
  let W'Q := (C • W).baseChange Qbar
  have hp_ne : (p.val : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  obtain ⟨xD, yD, hD, hDe, hxD⟩ := hs12
  obtain ⟨lam', hlam', _, _, hEq2⟩ := additive_chord_eqs v Q ψ hψ W C hCu hW'a₁ hW'a₂
    (valGe_mono hW'a₃ (by omega)) hWa₁ hWa₂ hWa₃ hWa₄
    P₁ P₂ h12 x₁ y₁ h₁ hP₁ x₂ y₂ h₂ hP₂ xD yD hD hDe
    hx₁ (valGe_mono hy₁ (by omega)) hx₂ (valGe_mono hy₂ (by omega)) hxD
  set x₁' := x₁ - algebraMap ℚ Qbar C.r
  set y₁' := y₁ - algebraMap ℚ Qbar C.s * x₁' - algebraMap ℚ Qbar C.t
  set x₂' := x₂ - algebraMap ℚ Qbar C.r
  set y₂' := y₂ - algebraMap ℚ Qbar C.s * x₂' - algebraMap ℚ Qbar C.t
  have hsum_ge : ValGe v Q ψ hψ (x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'Q.a₂ * (x₁' + x₂') + W'Q.a₄) 3 := by
    have : x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'Q.a₂ * (x₁' + x₂') + W'Q.a₄ =
        lam' * (y₁' - y₂') + W'Q.a₁ * y₁' := by linear_combination hEq2
    rw [this]
    exact valGe_add (valGe_mono (valGe_mul hlam' (valGe_sub hy₁ hy₂)) (by omega))
      (valGe_mono (valGe_mul hW'a₁ hy₁) (by omega))
  have hres0 : resRel Q ψ ((x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'Q.a₂ * (x₁' + x₂') + W'Q.a₄) / (p.val : Qbar) ^ 2) 0 :=
    (valGe_succ_iff_div_res_zero v Q ψ hψ hsum_ge.1 2).mp hsum_ge
  have hsplit : (x₁' ^ 2 + x₁' * x₂' + x₂' ^ 2 + W'Q.a₂ * (x₁' + x₂') + W'Q.a₄) / (p.val : Qbar) ^ 2 =
      (x₁' / (p.val : Qbar)) ^ 2 + (x₁' / (p.val : Qbar)) * (x₂' / (p.val : Qbar)) +
      (x₂' / (p.val : Qbar)) ^ 2 + (W'Q.a₂ / (p.val : Qbar)) * (x₁' / (p.val : Qbar) + x₂' / (p.val : Qbar)) +
      W'Q.a₄ / (p.val : Qbar) ^ 2 := by field_simp [hp_ne]
  rw [hsplit] at hres0
  have hlhs := res_add hψ (res_add hψ (res_add hψ (res_add hψ (res_pow hψ hα₁ 2) (res_mul hψ hα₁ hα₂))
    (res_pow hψ hα₂ 2)) (res_mul hψ hb₂_res (res_add hψ hα₁ hα₂))) hb₄_res
  have h0 : α ^ 2 + α * α + α ^ 2 + b₂ * (α + α) + b₄ = 0 := res_unique hψ hlhs hres0
  apply hder_ne; linear_combination h0

-- Stage 3 of the additive pigeonhole (Types IV*, III*, II* + IsMinimal contradiction)
private lemma additive_no_four_singular_stage3
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic)
    (hWm : (W.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (hWa₁ : ValGe v Q ψ hψ (W.baseChange Qbar).a₁ 0)
    (hWa₂ : ValGe v Q ψ hψ (W.baseChange Qbar).a₂ 0)
    (hWa₃ : ValGe v Q ψ hψ (W.baseChange Qbar).a₃ 0)
    (hWa₄ : ValGe v Q ψ hψ (W.baseChange Qbar).a₄ 0)
    (C₂ : WeierstrassCurve.VariableChange ℚ) (hC₂u : C₂.u = 1)
    (hC₂a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₁) 1)
    (hC₂a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₂) 2)
    (hC₂a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₃) 2)
    (hC₂a₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₄) 3)
    (hC₂a₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₆) 4)
    (hxy_ge2 : ∀ (C : WeierstrassCurve.VariableChange ℚ), C.u = 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₁) 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₂) 2 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₃) 2 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₄) 3 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₆) 4 →
      ∀ (x y : Qbar), (W.toAffine.baseChange Qbar).Nonsingular x y →
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1 →
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 1 →
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 2 ∧
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 2)
    (hshift_eq : ∀ (C : WeierstrassCurve.VariableChange ℚ), C.u = 1 →
      ∀ (x y : Qbar), (W.toAffine.baseChange Qbar).Nonsingular x y →
        let W'Q := (C • W).baseChange Qbar
        let x' := x - algebraMap ℚ Qbar C.r
        let y' := y - algebraMap ℚ Qbar C.s * x' - algebraMap ℚ Qbar C.t
        y' ^ 2 + W'Q.a₁ * x' * y' + W'Q.a₃ * y' =
          x' ^ 3 + W'Q.a₂ * x' ^ 2 + W'Q.a₄ * x' + W'Q.a₆)
    (P₁ P₂ P₃ : (W.toAffine.baseChange Qbar).Point)
    (hne12 : P₁ ≠ P₂) (hne13 : P₁ ≠ P₃) (hne23 : P₂ ≠ P₃)
    (hS₁ : ∃ x y h, P₁ = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
      ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1)
    (hS₂ : ∃ x y h, P₂ = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
      ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1)
    (hS₃ : ∃ x y h, P₃ = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
      ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1)
    (hS12 : ∃ x y h, P₁ - P₂ = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1)
    (hS13 : ∃ x y h, P₁ - P₃ = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1)
    (hS23 : ∃ x y h, P₂ - P₃ = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1) :
    False := by
  let p := primesEquiv v
  have hp_ne : (p.val : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  -- CASE 6 (Type IV*): if ¬ ValGe (a₃² + 4 a₆) 5, apply additive_type_IV_contra (d = 2) on (P₁, P₂, P₃)!
  by_cases hb₆_5 : ValGe v Q ψ hψ (algebraMap ℚ Qbar ((C₂ • W).a₃ ^ 2 + 4 * (C₂ • W).a₆)) 5
  swap
  · obtain ⟨x₁, y₁, h₁, hP₁, hx₁_1, hy₁_1⟩ := hS₁
    obtain ⟨x₂, y₂, h₂, hP₂, hx₂_1, hy₂_1⟩ := hS₂
    obtain ⟨x₃, y₃, h₃, hP₃, hx₃_1, hy₃_1⟩ := hS₃
    have ⟨hx₁_2, hy₁_2⟩ := hxy_ge2 C₂ hC₂u hC₂a₁ hC₂a₂ hC₂a₃ hC₂a₄ hC₂a₆ x₁ y₁ h₁ hx₁_1 hy₁_1
    have ⟨hx₂_2, hy₂_2⟩ := hxy_ge2 C₂ hC₂u hC₂a₁ hC₂a₂ hC₂a₃ hC₂a₄ hC₂a₆ x₂ y₂ h₂ hx₂_1 hy₂_1
    have ⟨hx₃_2, hy₃_2⟩ := hxy_ge2 C₂ hC₂u hC₂a₁ hC₂a₂ hC₂a₃ hC₂a₄ hC₂a₆ x₃ y₃ h₃ hx₃_1 hy₃_1
    exact additive_type_IV_contra v Q ψ hψ W C₂ hC₂u 2 (Or.inr rfl)
      hC₂a₁ hC₂a₂ hC₂a₃ hC₂a₄ hC₂a₆ hb₆_5 hWa₁ hWa₂ hWa₃ hWa₄
      P₁ P₂ P₃ hne12 hne13 hne23 x₁ y₁ h₁ hP₁ x₂ y₂ h₂ hP₂ x₃ y₃ h₃ hP₃
      hx₁_2 hy₁_2 hx₂_2 hy₂_2 hx₃_2 hy₃_2 hS12 hS13 hS23
  -- Shift 3b: b₆/p⁴ ≡ 0 mod p => shift t by c₂ * p² so ValGe a₃ ≥ 3, ValGe a₆ ≥ 5!
  obtain ⟨a3_bar2, ha3_res2, ha3_frob2⟩ := res_rat_div_pow_frob v Q ψ hψ (C₂ • W).a₃ 2 hC₂a₃
  obtain ⟨a6_bar2, ha6_res2, ha6_frob2⟩ := res_rat_div_pow_frob v Q ψ hψ (C₂ • W).a₆ 4 hC₂a₆
  have hdisc2 : a3_bar2 ^ 2 + 4 * a6_bar2 = 0 := by
    have h0 : resRel Q ψ (algebraMap ℚ Qbar ((C₂ • W).a₃ ^ 2 + 4 * (C₂ • W).a₆) / (p.val : Qbar) ^ 4) 0 :=
      (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 4).mp hb₆_5
    have hsplit : algebraMap ℚ Qbar ((C₂ • W).a₃ ^ 2 + 4 * (C₂ • W).a₆) / (p.val : Qbar) ^ 4 =
        (algebraMap ℚ Qbar (C₂ • W).a₃ / (p.val : Qbar) ^ 2) ^ 2 +
        4 * (algebraMap ℚ Qbar (C₂ • W).a₆ / (p.val : Qbar) ^ 4) := by
      simp only [map_add, map_pow, map_mul, map_ofNat]; field_simp [hp_ne]
    rw [hsplit] at h0
    have hlhs := res_add hψ (res_pow hψ ha3_res2 2)
      (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 4) ha6_res2)
    exact res_unique hψ hlhs h0
  obtain ⟨c₂, hc₂_1, hc₂_2⟩ := exists_int_double_quad_root v ha3_frob2 ha6_frob2 hdisc2
  let S₃ : WeierstrassCurve.VariableChange ℚ := ⟨1, 0, 0, (c₂ : ℚ) * (p.val : ℚ) ^ 2⟩
  let C₃ : WeierstrassCurve.VariableChange ℚ := S₃ * C₂
  have hC₃u : C₃.u = 1 := by simp [C₃, S₃, WeierstrassCurve.VariableChange.mul_def, hC₂u]
  have hC₃r : C₃.r = C₂.r := by simp [C₃, S₃, WeierstrassCurve.VariableChange.mul_def, hC₂u]
  have hC₃s : C₃.s = C₂.s := by simp [C₃, S₃, WeierstrassCurve.VariableChange.mul_def, hC₂u]
  have hC₃t : C₃.t - C₂.t = (c₂ : ℚ) * (p.val : ℚ) ^ 2 := by
    simp [C₃, S₃, WeierstrassCurve.VariableChange.mul_def, hC₂u]
  have hC₃_W : C₃ • W = S₃ • (C₂ • W) := mul_smul S₃ C₂ W
  have hc₂p2 : ValGe v Q ψ hψ ((c₂ : Qbar) * (p.val : Qbar) ^ 2) 2 := by
    simpa using valGe_mul (valGe_of_res (isUnram_intCast Q c₂) (res_intCast hψ c₂))
      (valGe_pow (valGe_prime v Q ψ hψ) 2)
  have hC₃a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃ • W).a₁) 1 := by
    rw [hC₃_W]; simpa [S₃, WeierstrassCurve.variableChange_def] using hC₂a₁
  have hC₃a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃ • W).a₂) 2 := by
    rw [hC₃_W]; simpa [S₃, WeierstrassCurve.variableChange_def] using hC₂a₂
  have hC₃a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃ • W).a₃) 3 := by
    rw [hC₃_W]
    apply (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 2).mpr
    have hsplit : algebraMap ℚ Qbar (S₃ • (C₂ • W)).a₃ / (p.val : Qbar) ^ 2 =
        algebraMap ℚ Qbar (C₂ • W).a₃ / (p.val : Qbar) ^ 2 + 2 * (c₂ : Qbar) := by
      generalize C₂ • W = W₂
      simp only [S₃, WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        zero_mul, add_zero, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_natCast]
      field_simp [hp_ne]
    rw [hsplit, ← hc₂_1]
    exact res_add hψ ha3_res2
      (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) (res_intCast hψ c₂))
  have hC₃a₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃ • W).a₄) 3 := by
    rw [hC₃_W]
    have hdef : algebraMap ℚ Qbar (S₃ • (C₂ • W)).a₄ =
        algebraMap ℚ Qbar (C₂ • W).a₄ - ((c₂ : Qbar) * (p.val : Qbar) ^ 2) * algebraMap ℚ Qbar (C₂ • W).a₁ := by
      generalize C₂ • W = W₂; simp [S₃, WeierstrassCurve.variableChange_def]
    rw [hdef]
    exact valGe_sub hC₂a₄ (valGe_mono (valGe_mul hc₂p2 hC₂a₁) (by omega))
  have hC₃a₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃ • W).a₆) 5 := by
    rw [hC₃_W]
    apply (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 4).mpr
    have hsplit : algebraMap ℚ Qbar (S₃ • (C₂ • W)).a₆ / (p.val : Qbar) ^ 4 =
        algebraMap ℚ Qbar (C₂ • W).a₆ / (p.val : Qbar) ^ 4 -
        (c₂ : Qbar) * (algebraMap ℚ Qbar (C₂ • W).a₃ / (p.val : Qbar) ^ 2) - (c₂ : Qbar) ^ 2 := by
      generalize C₂ • W = W₂
      simp only [S₃, WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        zero_mul, mul_zero, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
        map_sub, map_mul, map_pow, map_intCast, map_natCast]
      field_simp [hp_ne]
    rw [hsplit, ← hc₂_2]
    exact res_sub hψ (res_sub hψ ha6_res2 (res_mul hψ (res_intCast hψ c₂) ha3_res2))
      (res_pow hψ (res_intCast hψ c₂) 2)
  have hC₃_compat : ∀ x y,
      (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
       ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1) →
      (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₃.r) 1 ∧
       ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₃.s * (x - algebraMap ℚ Qbar C₃.r) - algebraMap ℚ Qbar C₃.t) 1) := by
    intro x y ⟨hx, hy⟩
    rw [hC₃r, hC₃s]
    refine ⟨hx, ?_⟩
    have hdt : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃.t - C₂.t)) 1 := by
      rw [hC₃t, map_mul, map_pow, map_intCast, map_natCast]
      exact valGe_mono hc₂p2 (by omega)
    have hrew : y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₃.t =
        (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) -
        algebraMap ℚ Qbar (C₃.t - C₂.t) := by rw [map_sub]; ring
    rw [hrew]; exact valGe_sub hy hdt
  -- Now on C₃, EVERY singular point has ValGe x' ≥ 2 AND ValGe y' ≥ 3!
  have hxy_23 : ∀ (x y : Qbar), (W.toAffine.baseChange Qbar).Nonsingular x y →
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₃.r) 1 →
      ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₃.s * (x - algebraMap ℚ Qbar C₃.r) - algebraMap ℚ Qbar C₃.t) 1 →
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₃.r) 2 ∧
      ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₃.s * (x - algebraMap ℚ Qbar C₃.r) - algebraMap ℚ Qbar C₃.t) 3 := by
    intro x y hns hx1 hy1
    have ⟨hx2, hy2⟩ := hxy_ge2 C₃ hC₃u hC₃a₁ hC₃a₂ (valGe_mono hC₃a₃ (by omega)) hC₃a₄
      (valGe_mono hC₃a₆ (by omega)) x y hns hx1 hy1
    refine ⟨hx2, ⟨hy2.1, ?_⟩⟩
    set x' := x - algebraMap ℚ Qbar C₃.r
    set y' := y - algebraMap ℚ Qbar C₃.s * x' - algebraMap ℚ Qbar C₃.t
    have heq := hshift_eq C₃ hC₃u x y hns
    have hy2_ge5 : ValGe v Q ψ hψ (y' ^ 2) 5 := by
      have : y' ^ 2 = x' ^ 3 + ((C₃ • W).baseChange Qbar).a₂ * x' ^ 2 +
          ((C₃ • W).baseChange Qbar).a₄ * x' + ((C₃ • W).baseChange Qbar).a₆ -
          ((C₃ • W).baseChange Qbar).a₁ * x' * y' - ((C₃ • W).baseChange Qbar).a₃ * y' := by
        linear_combination heq
      rw [this]
      exact valGe_sub (valGe_sub (valGe_add (valGe_add (valGe_add (valGe_mono (valGe_pow hx2 3) (by omega))
        (valGe_mono (valGe_mul hC₃a₂ (valGe_pow hx2 2)) (by omega)))
        (valGe_mono (valGe_mul hC₃a₄ hx2) (by omega))) hC₃a₆)
        (valGe_mono (valGe_mul (valGe_mul hC₃a₁ hx2) hy2) (by omega)))
        (valGe_mono (valGe_mul hC₃a₃ hy2) (by omega))
    by_cases hy0 : y' = 0
    · exact Or.inl hy0
    · right
      have hge5 := hy2_ge5.2.resolve_left (pow_ne_zero 2 hy0)
      rw [sq, uval_mul v Q ψ hψ hy2.1 hy0 hy2.1 hy0] at hge5; omega
  -- CASE 7 (Type III*): if ¬ ValGe (C₃ • W).a₄ 4, Eq 2 on (P₁, P₂) gives ValGe a₄ 4!
  by_cases hC₃a₄_4 : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃ • W).a₄) 4
  swap
  · obtain ⟨x₁, y₁, h₁, hP₁, hx₁₀, hy₁₀⟩ := hS₁
    obtain ⟨x₂, y₂, h₂, hP₂, hx₂₀, hy₂₀⟩ := hS₂
    obtain ⟨xD, yD, hD, hDe, hxD₀⟩ := hS12
    have ⟨hx₁_1, hy₁_1⟩ := hC₃_compat x₁ y₁ ⟨hx₁₀, hy₁₀⟩
    have ⟨hx₂_1, hy₂_1⟩ := hC₃_compat x₂ y₂ ⟨hx₂₀, hy₂₀⟩
    have hxD_1 : ValGe v Q ψ hψ (xD - algebraMap ℚ Qbar C₃.r) 1 := by rw [hC₃r]; exact hxD₀
    have ⟨hx₁_2, hy₁_3⟩ := hxy_23 x₁ y₁ h₁ hx₁_1 hy₁_1
    have ⟨hx₂_2, hy₂_3⟩ := hxy_23 x₂ y₂ h₂ hx₂_1 hy₂_1
    obtain ⟨lam', hlam', _, _, hEq2⟩ := additive_chord_eqs v Q ψ hψ W C₃ hC₃u hC₃a₁
      (valGe_mono hC₃a₂ (by omega)) (valGe_mono hC₃a₃ (by omega)) hWa₁ hWa₂ hWa₃ hWa₄
      P₁ P₂ hne12 x₁ y₁ h₁ hP₁ x₂ y₂ h₂ hP₂ xD yD hD hDe hx₁_1 hy₁_1 hx₂_1 hy₂_1 hxD_1
    apply hC₃a₄_4
    set x₁' := x₁ - algebraMap ℚ Qbar C₃.r
    set y₁' := y₁ - algebraMap ℚ Qbar C₃.s * x₁' - algebraMap ℚ Qbar C₃.t
    set x₂' := x₂ - algebraMap ℚ Qbar C₃.r
    set y₂' := y₂ - algebraMap ℚ Qbar C₃.s * x₂' - algebraMap ℚ Qbar C₃.t
    have : algebraMap ℚ Qbar (C₃ • W).a₄ = lam' * (y₁' - y₂') + ((C₃ • W).baseChange Qbar).a₁ * y₁' -
        x₁' ^ 2 - x₁' * x₂' - x₂' ^ 2 - ((C₃ • W).baseChange Qbar).a₂ * (x₁' + x₂') := by
      change ((C₃ • W).baseChange Qbar).a₄ = _; linear_combination hEq2
    rw [this]
    exact valGe_sub (valGe_sub (valGe_sub (valGe_sub (valGe_add
      (valGe_mono (valGe_mul hlam' (valGe_sub hy₁_3 hy₂_3)) (by omega))
      (valGe_mono (valGe_mul hC₃a₁ hy₁_3) (by omega)))
      (valGe_mono (valGe_pow hx₁_2 2) (by omega)))
      (valGe_mono (valGe_mul hx₁_2 hx₂_2) (by omega)))
      (valGe_mono (valGe_pow hx₂_2 2) (by omega)))
      (valGe_mono (valGe_mul hC₃a₂ (valGe_add hx₁_2 hx₂_2)) (by omega))
  -- CASE 8 (Type II*): if ¬ ValGe (C₃ • W).a₆ 6, NO singular point can exist!
  by_cases hC₃a₆_6 : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₃ • W).a₆) 6
  swap
  · obtain ⟨x₁, y₁, h₁, _, hx₁₀, hy₁₀⟩ := hS₁
    have ⟨hx₁_1, hy₁_1⟩ := hC₃_compat x₁ y₁ ⟨hx₁₀, hy₁₀⟩
    have ⟨hx₁_2, hy₁_3⟩ := hxy_23 x₁ y₁ h₁ hx₁_1 hy₁_1
    have heq := hshift_eq C₃ hC₃u x₁ y₁ h₁
    apply hC₃a₆_6
    set x₁' := x₁ - algebraMap ℚ Qbar C₃.r
    set y₁' := y₁ - algebraMap ℚ Qbar C₃.s * x₁' - algebraMap ℚ Qbar C₃.t
    have : algebraMap ℚ Qbar (C₃ • W).a₆ = y₁' ^ 2 + ((C₃ • W).baseChange Qbar).a₁ * x₁' * y₁' +
        ((C₃ • W).baseChange Qbar).a₃ * y₁' - x₁' ^ 3 - ((C₃ • W).baseChange Qbar).a₂ * x₁' ^ 2 -
        ((C₃ • W).baseChange Qbar).a₄ * x₁' := by
      change ((C₃ • W).baseChange Qbar).a₆ = _; linear_combination -heq
    rw [this]
    exact valGe_sub (valGe_sub (valGe_sub (valGe_add (valGe_add (valGe_pow hy₁_3 2)
      (valGe_mono (valGe_mul (valGe_mul hC₃a₁ hx₁_2) hy₁_3) (by omega)))
      (valGe_mono (valGe_mul hC₃a₃ hy₁_3) (by omega)))
      (valGe_mono (valGe_pow hx₁_2 3) (by omega)))
      (valGe_mono (valGe_mul hC₃a₂ (valGe_pow hx₁_2 2)) (by omega)))
      (valGe_mono (valGe_mul hC₃a₄_4 hx₁_2) (by omega))
  -- CASE 9: ValGe a₁ ≥ 1, a₂ ≥ 2, a₃ ≥ 3, a₄ ≥ 4, a₆ ≥ 6 contradicts W.IsMinimal R!
  exact not_all_high_val_of_isMinimal v Q ψ hψ W hW hWm C₃ hC₃u hC₃a₁ hC₃a₂ hC₃a₃ hC₃a₄_4 hC₃a₆_6

-- Core 4-point additive pigeonhole theorem on a minimal model W with W' = C₀ • W having all ValGe ≥ 1
private lemma additive_no_four_singular
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic)
    (hWm : (W.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
    (hWa₁ : ValGe v Q ψ hψ (W.baseChange Qbar).a₁ 0)
    (hWa₂ : ValGe v Q ψ hψ (W.baseChange Qbar).a₂ 0)
    (hWa₃ : ValGe v Q ψ hψ (W.baseChange Qbar).a₃ 0)
    (hWa₄ : ValGe v Q ψ hψ (W.baseChange Qbar).a₄ 0)
    (C₀ : WeierstrassCurve.VariableChange ℚ) (hC₀u : C₀.u = 1)
    (_hC₀r_int : ∃ m : ℤ, C₀.r = m) (hC₀s_int : ∃ m : ℤ, C₀.s = m) (_hC₀t_int : ∃ m : ℤ, C₀.t = m)
    (ha₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₁) 1)
    (ha₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₂) 1)
    (ha₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₃) 1)
    (ha₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₄) 1)
    (_ha₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₆) 1) :
    let sing := fun P : (W.toAffine.baseChange Qbar).Point =>
      ∃ (x y : Qbar) (h : (W.toAffine.baseChange Qbar).Nonsingular x y),
        P = Affine.Point.some x y h ∧
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1
    ¬ ∃ P₁ P₂ P₃ P₄ : (W.toAffine.baseChange Qbar).Point,
        sing P₁ ∧ sing P₂ ∧ sing P₃ ∧ sing P₄ ∧
        sing (P₁ - P₂) ∧ sing (P₁ - P₃) ∧ sing (P₁ - P₄) ∧
        sing (P₂ - P₃) ∧ sing (P₂ - P₄) ∧ sing (P₃ - P₄) := by
  let p : Nat.Primes := primesEquiv v
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let kbar := AlgebraicClosure k
  have hp_ne : (p.val : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  -- Helper: any integral shift C = ⟨1, r, s, t⟩ with C.r ≡ C₀.r, C.s = C₀.s, C.t ≡ C₀.t (mod p) preserves sing!
  have hsing_compat : ∀ (C : WeierstrassCurve.VariableChange ℚ), C.u = 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C.r - C₀.r)) 1 →
      C.s = C₀.s →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C.t - C₀.t)) 1 →
      ∀ (x y : Qbar),
        (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
         ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) ↔
        (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1 ∧
         ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 1) := by
    intro C _ hr hs ht x y
    obtain ⟨ms, hms⟩ := hC₀s_int
    have hSq0 : ValGe v Q ψ hψ (algebraMap ℚ Qbar C₀.s) 0 := by
      rw [hms, map_intCast]; exact valGe_of_res (isUnram_intCast Q ms) (res_intCast hψ ms)
    have hrew_x : x - algebraMap ℚ Qbar C.r = (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar (C.r - C₀.r) := by
      rw [map_sub]; ring
    have hrew_y : y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t =
        (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) +
        (algebraMap ℚ Qbar C₀.s * algebraMap ℚ Qbar (C.r - C₀.r) - algebraMap ℚ Qbar (C.t - C₀.t)) := by
      rw [hs, map_sub, map_sub]; ring
    have hsy : ValGe v Q ψ hψ (algebraMap ℚ Qbar C₀.s * algebraMap ℚ Qbar (C.r - C₀.r) - algebraMap ℚ Qbar (C.t - C₀.t)) 1 :=
      valGe_sub (by simpa using valGe_mul hSq0 hr) ht
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨by rw [hrew_x]; exact valGe_sub hx hr, by rw [hrew_y]; exact valGe_add hy hsy⟩
    · rintro ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · have : x - algebraMap ℚ Qbar C₀.r = (x - algebraMap ℚ Qbar C.r) + algebraMap ℚ Qbar (C.r - C₀.r) := by
          rw [map_sub]; ring
        rw [this]; exact valGe_add hx hr
      · have : y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t =
            (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) -
            (algebraMap ℚ Qbar C₀.s * algebraMap ℚ Qbar (C.r - C₀.r) - algebraMap ℚ Qbar (C.t - C₀.t)) := by
          rw [hs, map_sub, map_sub]; ring
        rw [this]; exact valGe_sub hy hsy
  -- Helper: shifted Weierstrass equation for any C with C.u = 1
  have hshift_eq : ∀ (C : WeierstrassCurve.VariableChange ℚ), C.u = 1 →
      ∀ (x y : Qbar), (W.toAffine.baseChange Qbar).Nonsingular x y →
        let W'Q := (C • W).baseChange Qbar
        let x' := x - algebraMap ℚ Qbar C.r
        let y' := y - algebraMap ℚ Qbar C.s * x' - algebraMap ℚ Qbar C.t
        y' ^ 2 + W'Q.a₁ * x' * y' + W'Q.a₃ * y' = x' ^ 3 + W'Q.a₂ * x' ^ 2 + W'Q.a₄ * x' + W'Q.a₆ := by
    intro C hCu x y hns
    have h0 := hns.left; rw [Affine.equation_iff] at h0
    have hCeq : C = WeierstrassCurve.VariableChange.mk 1 C.r C.s C.t := by
      cases C; simp only at hCu; subst hCu; rfl
    have h1 := (shifted_weierstrass_eq (W.baseChange Qbar) (algebraMap ℚ Qbar C.r)
      (algebraMap ℚ Qbar C.s) (algebraMap ℚ Qbar C.t) x y).mp h0
    have hW'eq : (C • W).baseChange Qbar = WeierstrassCurve.VariableChange.mk 1 (algebraMap ℚ Qbar C.r)
        (algebraMap ℚ Qbar C.s) (algebraMap ℚ Qbar C.t) • (W.baseChange Qbar) := by
      rw [hCeq]; ext <;> simp [WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [hW'eq]; exact h1
  -- Helper: distinctness from sing (P - Q)
  have hne_of_sing : ∀ {P A : (W.toAffine.baseChange Qbar).Point},
      (∃ x y h, P - A = Affine.Point.some x y h ∧
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) →
      P ≠ A := by
    rintro P A ⟨x, y, h, hEq, _, _⟩ rfl
    rw [sub_self] at hEq; cases hEq
  intro sing
  rintro ⟨P₁, P₂, P₃, P₄, hS₁, hS₂, hS₃, hS₄, hS12, hS13, hS14, hS23, hS24, hS34⟩
  have hne12 : P₁ ≠ P₂ := hne_of_sing hS12
  have hne13 : P₁ ≠ P₃ := hne_of_sing hS13
  have hne14 : P₁ ≠ P₄ := hne_of_sing hS14
  have hne23 : P₂ ≠ P₃ := hne_of_sing hS23
  have hne24 : P₂ ≠ P₄ := hne_of_sing hS24
  have hne34 : P₃ ≠ P₄ := hne_of_sing hS34
  -- CASE 1 (Type II): if ¬ ValGe a₆ 2, NO singular point can exist!
  by_cases ha₆_2 : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₆) 2
  swap
  · obtain ⟨x₁, y₁, h₁, _, hx₁, hy₁⟩ := hS₁
    have heq := hshift_eq C₀ hC₀u x₁ y₁ h₁
    apply ha₆_2
    set x₁' := x₁ - algebraMap ℚ Qbar C₀.r
    set y₁' := y₁ - algebraMap ℚ Qbar C₀.s * x₁' - algebraMap ℚ Qbar C₀.t
    have : algebraMap ℚ Qbar (C₀ • W).a₆ = y₁' ^ 2 + ((C₀ • W).baseChange Qbar).a₁ * x₁' * y₁' +
        ((C₀ • W).baseChange Qbar).a₃ * y₁' - x₁' ^ 3 - ((C₀ • W).baseChange Qbar).a₂ * x₁' ^ 2 -
        ((C₀ • W).baseChange Qbar).a₄ * x₁' := by
      change ((C₀ • W).baseChange Qbar).a₆ = _; linear_combination -heq
    rw [this]
    exact valGe_sub (valGe_sub (valGe_sub (valGe_add (valGe_add (valGe_pow hy₁ 2)
      (valGe_mono (valGe_mul (valGe_mul ha₁ hx₁) hy₁) (by omega)))
      (valGe_mono (valGe_mul ha₃ hy₁) (by omega)))
      (valGe_mono (valGe_pow hx₁ 3) (by omega)))
      (valGe_mono (valGe_mul ha₂ (valGe_pow hx₁ 2)) (by omega)))
      (valGe_mono (valGe_mul ha₄ hx₁) (by omega))
  -- CASE 2 (Type III): if ¬ ValGe a₄ 2, Eq 2 on (P₁, P₂) gives ValGe a₄ 2!
  by_cases ha₄_2 : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₄) 2
  swap
  · obtain ⟨x₁, y₁, h₁, hP₁, hx₁, hy₁⟩ := hS₁
    obtain ⟨x₂, y₂, h₂, hP₂, hx₂, hy₂⟩ := hS₂
    obtain ⟨xD, yD, hD, hDe, hxD, _⟩ := hS12
    obtain ⟨lam', hlam', _, _, hEq2⟩ := additive_chord_eqs v Q ψ hψ W C₀ hC₀u ha₁ ha₂ ha₃
      hWa₁ hWa₂ hWa₃ hWa₄ P₁ P₂ hne12 x₁ y₁ h₁ hP₁ x₂ y₂ h₂ hP₂ xD yD hD hDe hx₁ hy₁ hx₂ hy₂ hxD
    apply ha₄_2
    set x₁' := x₁ - algebraMap ℚ Qbar C₀.r
    set y₁' := y₁ - algebraMap ℚ Qbar C₀.s * x₁' - algebraMap ℚ Qbar C₀.t
    set x₂' := x₂ - algebraMap ℚ Qbar C₀.r
    set y₂' := y₂ - algebraMap ℚ Qbar C₀.s * x₂' - algebraMap ℚ Qbar C₀.t
    have : algebraMap ℚ Qbar (C₀ • W).a₄ = lam' * (y₁' - y₂') + ((C₀ • W).baseChange Qbar).a₁ * y₁' -
        x₁' ^ 2 - x₁' * x₂' - x₂' ^ 2 - ((C₀ • W).baseChange Qbar).a₂ * (x₁' + x₂') := by
      change ((C₀ • W).baseChange Qbar).a₄ = _; linear_combination hEq2
    rw [this]
    exact valGe_sub (valGe_sub (valGe_sub (valGe_sub (valGe_add
      (valGe_mul hlam' (valGe_sub hy₁ hy₂)) (valGe_mul ha₁ hy₁))
      (valGe_pow hx₁ 2)) (valGe_mul hx₁ hx₂)) (valGe_pow hx₂ 2))
      (valGe_mul ha₂ (valGe_add hx₁ hx₂))
  -- CASE 3 (Type IV): if ¬ ValGe (a₃² + 4 a₆) 3, apply additive_type_IV_contra (d = 1) on (P₁, P₂, P₃)!
  by_cases hb₆_3 : ValGe v Q ψ hψ (algebraMap ℚ Qbar ((C₀ • W).a₃ ^ 2 + 4 * (C₀ • W).a₆)) 3
  swap
  · obtain ⟨x₁, y₁, h₁, hP₁, hx₁, hy₁⟩ := hS₁
    obtain ⟨x₂, y₂, h₂, hP₂, hx₂, hy₂⟩ := hS₂
    obtain ⟨x₃, y₃, h₃, hP₃, hx₃, hy₃⟩ := hS₃
    exact additive_type_IV_contra v Q ψ hψ W C₀ hC₀u 1 (Or.inl rfl)
      ha₁ ha₂ ha₃ ha₄_2 ha₆_2 hb₆_3 hWa₁ hWa₂ hWa₃ hWa₄
      P₁ P₂ P₃ hne12 hne13 hne23 x₁ y₁ h₁ hP₁ x₂ y₂ h₂ hP₂ x₃ y₃ h₃ hP₃
      hx₁ hy₁ hx₂ hy₂ hx₃ hy₃
      (let ⟨x, y, h, he, hx, _⟩ := hS12; ⟨x, y, h, he, hx⟩)
      (let ⟨x, y, h, he, hx, _⟩ := hS13; ⟨x, y, h, he, hx⟩)
      (let ⟨x, y, h, he, hx, _⟩ := hS23; ⟨x, y, h, he, hx⟩)
  -- Shift 3a: b₆/p² ≡ 0 mod p => shift t by c₁ * p so ValGe a₃ ≥ 2, ValGe a₆ ≥ 3!
  obtain ⟨a3_bar, ha3_res, ha3_frob⟩ := res_rat_div_pow_frob v Q ψ hψ (C₀ • W).a₃ 1 ha₃
  obtain ⟨a6_bar, ha6_res, ha6_frob⟩ := res_rat_div_pow_frob v Q ψ hψ (C₀ • W).a₆ 2 ha₆_2
  have hdisc1 : a3_bar ^ 2 + 4 * a6_bar = 0 := by
    have h0 : resRel Q ψ (algebraMap ℚ Qbar ((C₀ • W).a₃ ^ 2 + 4 * (C₀ • W).a₆) / (p.val : Qbar) ^ 2) 0 :=
      (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 2).mp hb₆_3
    have hsplit : algebraMap ℚ Qbar ((C₀ • W).a₃ ^ 2 + 4 * (C₀ • W).a₆) / (p.val : Qbar) ^ 2 =
        (algebraMap ℚ Qbar (C₀ • W).a₃ / (p.val : Qbar)) ^ 2 +
        4 * (algebraMap ℚ Qbar (C₀ • W).a₆ / (p.val : Qbar) ^ 2) := by
      simp only [map_add, map_pow, map_mul, map_ofNat]; field_simp [hp_ne]
    rw [hsplit] at h0
    have hlhs := res_add hψ (res_pow hψ (by simpa using ha3_res) 2)
      (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 4) ha6_res)
    exact res_unique hψ hlhs h0
  obtain ⟨c₁, hc₁_1, hc₁_2⟩ := exists_int_double_quad_root v ha3_frob ha6_frob hdisc1
  let S₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, 0, 0, (c₁ : ℚ) * (p.val : ℚ)⟩
  let C₁ : WeierstrassCurve.VariableChange ℚ := S₁ * C₀
  have hC₁u : C₁.u = 1 := by simp [C₁, S₁, WeierstrassCurve.VariableChange.mul_def, hC₀u]
  have hC₁r : C₁.r = C₀.r := by simp [C₁, S₁, WeierstrassCurve.VariableChange.mul_def, hC₀u]
  have hC₁s : C₁.s = C₀.s := by simp [C₁, S₁, WeierstrassCurve.VariableChange.mul_def, hC₀u]
  have hC₁t : C₁.t - C₀.t = (c₁ : ℚ) * (p.val : ℚ) := by
    simp [C₁, S₁, WeierstrassCurve.VariableChange.mul_def, hC₀u]
  have hC₁_W : C₁ • W = S₁ • (C₀ • W) := mul_smul S₁ C₀ W
  have hC₁a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₁ • W).a₁) 1 := by
    rw [hC₁_W]; simpa [S₁, WeierstrassCurve.variableChange_def] using ha₁
  have hC₁a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₁ • W).a₂) 1 := by
    rw [hC₁_W]; simpa [S₁, WeierstrassCurve.variableChange_def] using ha₂
  have hC₁a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₁ • W).a₃) 2 := by
    rw [hC₁_W]
    apply (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 1).mpr
    have hsplit : algebraMap ℚ Qbar (S₁ • (C₀ • W)).a₃ / (p.val : Qbar) ^ 1 =
        algebraMap ℚ Qbar (C₀ • W).a₃ / (p.val : Qbar) + 2 * (c₁ : Qbar) := by
      generalize C₀ • W = W₀
      simp only [S₁, WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        zero_mul, add_zero, map_add, map_mul, map_ofNat, map_intCast, map_natCast, pow_one]
      field_simp [hp_ne]
    rw [hsplit, ← hc₁_1]
    exact res_add hψ (by simpa using ha3_res)
      (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) (res_intCast hψ c₁))
  have hC₁a₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₁ • W).a₄) 2 := by
    rw [hC₁_W]
    have hdef : algebraMap ℚ Qbar (S₁ • (C₀ • W)).a₄ =
        algebraMap ℚ Qbar (C₀ • W).a₄ - ((c₁ : Qbar) * (p.val : Qbar)) * algebraMap ℚ Qbar (C₀ • W).a₁ := by
      generalize C₀ • W = W₀; simp [S₁, WeierstrassCurve.variableChange_def]
    rw [hdef]
    have hcp : ValGe v Q ψ hψ ((c₁ : Qbar) * (p.val : Qbar)) 1 := by
      simpa using valGe_mul (valGe_of_res (isUnram_intCast Q c₁) (res_intCast hψ c₁))
        (valGe_prime v Q ψ hψ)
    exact valGe_sub ha₄_2 (valGe_mono (valGe_mul hcp ha₁) (by omega))
  have hC₁a₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₁ • W).a₆) 3 := by
    rw [hC₁_W]
    apply (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 2).mpr
    have hsplit : algebraMap ℚ Qbar (S₁ • (C₀ • W)).a₆ / (p.val : Qbar) ^ 2 =
        algebraMap ℚ Qbar (C₀ • W).a₆ / (p.val : Qbar) ^ 2 -
        (c₁ : Qbar) * (algebraMap ℚ Qbar (C₀ • W).a₃ / (p.val : Qbar)) - (c₁ : Qbar) ^ 2 := by
      generalize C₀ • W = W₀
      simp only [S₁, WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        zero_mul, mul_zero, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
        map_sub, map_mul, map_pow, map_intCast, map_natCast]
      field_simp [hp_ne]
    rw [hsplit, ← hc₁_2]
    exact res_sub hψ (res_sub hψ ha6_res (res_mul hψ (res_intCast hψ c₁) (by simpa using ha3_res)))
      (res_pow hψ (res_intCast hψ c₁) 2)
  -- Helper: on C₁ (or any C₂ with same valuations), EVERY singular point has ValGe y' ≥ 2!
  have hy_ge2_of_C : ∀ (C : WeierstrassCurve.VariableChange ℚ), C.u = 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₁) 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₂) 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₃) 2 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₄) 2 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₆) 3 →
      ∀ (x y : Qbar), (W.toAffine.baseChange Qbar).Nonsingular x y →
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1 →
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 1 →
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 2 := by
    intro C hCu ha1 ha2 ha3 ha4 ha6 x y hns hx hy
    set x' := x - algebraMap ℚ Qbar C.r
    set y' := y - algebraMap ℚ Qbar C.s * x' - algebraMap ℚ Qbar C.t
    have heq := hshift_eq C hCu x y hns
    have hy2_ge3 : ValGe v Q ψ hψ (y' ^ 2) 3 := by
      have : y' ^ 2 = x' ^ 3 + ((C • W).baseChange Qbar).a₂ * x' ^ 2 +
          ((C • W).baseChange Qbar).a₄ * x' + ((C • W).baseChange Qbar).a₆ -
          ((C • W).baseChange Qbar).a₁ * x' * y' - ((C • W).baseChange Qbar).a₃ * y' := by
        linear_combination heq
      rw [this]
      exact valGe_sub (valGe_sub (valGe_add (valGe_add (valGe_add (valGe_pow hx 3)
        (valGe_mono (valGe_mul ha2 (valGe_pow hx 2)) (by omega)))
        (valGe_mono (valGe_mul ha4 hx) (by omega))) ha6)
        (valGe_mono (valGe_mul (valGe_mul ha1 hx) hy) (by omega)))
        (valGe_mono (valGe_mul ha3 hy) (by omega))
    refine ⟨hy.1, ?_⟩
    by_cases hy0 : y' = 0
    · exact Or.inl hy0
    · right
      have hge3 := hy2_ge3.2.resolve_left (pow_ne_zero 2 hy0)
      rw [sq, uval_mul v Q ψ hψ hy.1 hy0 hy.1 hy0] at hge3
      omega
  have hC₁_compat : ∀ x y,
      (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
       ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) ↔
      (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₁.r) 1 ∧
       ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₁.s * (x - algebraMap ℚ Qbar C₁.r) - algebraMap ℚ Qbar C₁.t) 1) :=
    hsing_compat C₁ hC₁u (by rw [hC₁r, sub_self, map_zero]; exact valGe_zero v Q ψ hψ 1) hC₁s
      (by rw [hC₁t, map_mul, map_intCast, map_natCast]
          simpa using valGe_mul (valGe_of_res (isUnram_intCast Q c₁) (res_intCast hψ c₁)) (valGe_prime v Q ψ hψ))
  -- Cubic P_3(T) = T^3 + b₂ T^2 + b₄ T + b₆ over F_p
  obtain ⟨b₂, hb₂_res, hb₂_frob⟩ := res_rat_div_pow_frob v Q ψ hψ (C₁ • W).a₂ 1 hC₁a₂
  obtain ⟨b₄, hb₄_res, hb₄_frob⟩ := res_rat_div_pow_frob v Q ψ hψ (C₁ • W).a₄ 2 hC₁a₄
  obtain ⟨b₆, hb₆_res, hb₆_frob⟩ := res_rat_div_pow_frob v Q ψ hψ (C₁ • W).a₆ 3 hC₁a₆
  -- CASE 4 (Type I_0*): if P_3(T) has NO multiple root in kbar, pigeonhole on 4 points vs 3 roots!
  by_cases hmult : ∃ α : kbar, α ^ 3 + b₂ * α ^ 2 + b₄ * α + b₆ = 0 ∧ 3 * α ^ 2 + 2 * b₂ * α + b₄ = 0
  swap
  · -- For every singular point P on C₁, x'/p mod p is a root of P_3(T) (and P_3'(root) ≠ 0!)
    have hcub_root : ∀ (P : (W.toAffine.baseChange Qbar).Point) (x y : Qbar)
        (hns : (W.toAffine.baseChange Qbar).Nonsingular x y)
        (hx : ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₁.r) 1)
        (hy : ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₁.s * (x - algebraMap ℚ Qbar C₁.r) - algebraMap ℚ Qbar C₁.t) 2),
        ∃ α : kbar, resRel Q ψ ((x - algebraMap ℚ Qbar C₁.r) / (p.val : Qbar)) α ∧
          α ^ 3 + b₂ * α ^ 2 + b₄ * α + b₆ = 0 ∧ 3 * α ^ 2 + 2 * b₂ * α + b₄ ≠ 0 := by
      intro _ x y hns hx hy
      set x' := x - algebraMap ℚ Qbar C₁.r
      set y' := y - algebraMap ℚ Qbar C₁.s * x' - algebraMap ℚ Qbar C₁.t
      obtain ⟨α, hα_res⟩ := exists_res_div_pow v Q ψ hψ hx
      rw [pow_one] at hα_res
      have heq := hshift_eq C₁ hC₁u x y hns
      have hlhs_ge4 : ValGe v Q ψ hψ (x' ^ 3 + ((C₁ • W).baseChange Qbar).a₂ * x' ^ 2 +
          ((C₁ • W).baseChange Qbar).a₄ * x' + ((C₁ • W).baseChange Qbar).a₆) 4 := by
        rw [← heq]
        exact valGe_add (valGe_add (valGe_mono (valGe_pow hy 2) (by omega))
          (valGe_mono (valGe_mul (valGe_mul hC₁a₁ hx) hy) (by omega)))
          (valGe_mono (valGe_mul hC₁a₃ hy) (by omega))
      have hres0 := (valGe_succ_iff_div_res_zero v Q ψ hψ hlhs_ge4.1 3).mp hlhs_ge4
      have hsplit : (x' ^ 3 + ((C₁ • W).baseChange Qbar).a₂ * x' ^ 2 +
          ((C₁ • W).baseChange Qbar).a₄ * x' + ((C₁ • W).baseChange Qbar).a₆) / (p.val : Qbar) ^ 3 =
          (x' / (p.val : Qbar)) ^ 3 + (((C₁ • W).baseChange Qbar).a₂ / (p.val : Qbar)) * (x' / (p.val : Qbar)) ^ 2 +
          (((C₁ • W).baseChange Qbar).a₄ / (p.val : Qbar) ^ 2) * (x' / (p.val : Qbar)) +
          ((C₁ • W).baseChange Qbar).a₆ / (p.val : Qbar) ^ 3 := by field_simp [hp_ne]
      rw [hsplit] at hres0
      have hval_res := res_add hψ (res_add hψ (res_add hψ (res_pow hψ hα_res 3)
        (res_mul hψ (by simpa using hb₂_res) (res_pow hψ hα_res 2)))
        (res_mul hψ hb₄_res hα_res)) hb₆_res
      have hroot : α ^ 3 + b₂ * α ^ 2 + b₄ * α + b₆ = 0 := res_unique hψ hval_res hres0
      exact ⟨α, hα_res, hroot, fun hder => hmult ⟨α, hroot, hder⟩⟩
    obtain ⟨x₁, y₁, h₁, hP₁, hx₁₀, hy₁₀⟩ := hS₁
    obtain ⟨x₂, y₂, h₂, hP₂, hx₂₀, hy₂₀⟩ := hS₂
    obtain ⟨x₃, y₃, h₃, hP₃, hx₃₀, hy₃₀⟩ := hS₃
    obtain ⟨x₄, y₄, h₄, hP₄, hx₄₀, hy₄₀⟩ := hS₄
    have ⟨hx₁, hy₁_1⟩ := (hC₁_compat x₁ y₁).mp ⟨hx₁₀, hy₁₀⟩
    have ⟨hx₂, hy₂_1⟩ := (hC₁_compat x₂ y₂).mp ⟨hx₂₀, hy₂₀⟩
    have ⟨hx₃, hy₃_1⟩ := (hC₁_compat x₃ y₃).mp ⟨hx₃₀, hy₃₀⟩
    have ⟨hx₄, hy₄_1⟩ := (hC₁_compat x₄ y₄).mp ⟨hx₄₀, hy₄₀⟩
    have hy₁ := hy_ge2_of_C C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄ hC₁a₆ x₁ y₁ h₁ hx₁ hy₁_1
    have hy₂ := hy_ge2_of_C C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄ hC₁a₆ x₂ y₂ h₂ hx₂ hy₂_1
    have hy₃ := hy_ge2_of_C C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄ hC₁a₆ x₃ y₃ h₃ hx₃ hy₃_1
    have hy₄ := hy_ge2_of_C C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄ hC₁a₆ x₄ y₄ h₄ hx₄ hy₄_1
    obtain ⟨α₁, hα₁, hrt₁, hd₁⟩ := hcub_root P₁ x₁ y₁ h₁ hx₁ hy₁
    obtain ⟨α₂, hα₂, hrt₂, hd₂⟩ := hcub_root P₂ x₂ y₂ h₂ hx₂ hy₂
    obtain ⟨α₃, hα₃, hrt₃, hd₃⟩ := hcub_root P₃ x₃ y₃ h₃ hx₃ hy₃
    obtain ⟨α₄, hα₄, hrt₄, hd₄⟩ := hcub_root P₄ x₄ y₄ h₄ hx₄ hy₄
    -- 4 roots of a cubic in a field => at least 2 must be equal!
    have hpair : α₁ = α₂ ∨ α₁ = α₃ ∨ α₁ = α₄ ∨ α₂ = α₃ ∨ α₂ = α₄ ∨ α₃ = α₄ := by
      by_contra hne
      push Not at hne
      obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hne
      -- Factor (α₁ - αⱼ) out of P_3(α₁) - P_3(αⱼ) = 0, then (α₂ - α₃), etc.
      have q12 : α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2 + b₂ * (α₁ + α₂) + b₄ = 0 :=
        (mul_eq_zero.mp (show (α₁ - α₂) * _ = 0 by linear_combination hrt₁ - hrt₂)).resolve_left (sub_ne_zero.mpr h12)
      have q13 : α₁ ^ 2 + α₁ * α₃ + α₃ ^ 2 + b₂ * (α₁ + α₃) + b₄ = 0 :=
        (mul_eq_zero.mp (show (α₁ - α₃) * _ = 0 by linear_combination hrt₁ - hrt₃)).resolve_left (sub_ne_zero.mpr h13)
      have q14 : α₁ ^ 2 + α₁ * α₄ + α₄ ^ 2 + b₂ * (α₁ + α₄) + b₄ = 0 :=
        (mul_eq_zero.mp (show (α₁ - α₄) * _ = 0 by linear_combination hrt₁ - hrt₄)).resolve_left (sub_ne_zero.mpr h14)
      have l23 : α₁ + α₂ + α₃ + b₂ = 0 :=
        (mul_eq_zero.mp (show (α₂ - α₃) * _ = 0 by linear_combination q12 - q13)).resolve_left (sub_ne_zero.mpr h23)
      have l24 : α₁ + α₂ + α₄ + b₂ = 0 :=
        (mul_eq_zero.mp (show (α₂ - α₄) * _ = 0 by linear_combination q12 - q14)).resolve_left (sub_ne_zero.mpr h24)
      exact h34 (by linear_combination l23 - l24)
    have hlift_s : ∀ {P A : (W.toAffine.baseChange Qbar).Point},
        (∃ x y h, P - A = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) →
        ∃ x y h, P - A = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₁.r) 1 := by
      rintro P A ⟨x, y, h, he, hx, hy⟩
      exact ⟨x, y, h, he, ((hC₁_compat x y).mp ⟨hx, hy⟩).1⟩
    rcases hpair with h | h | h | h | h | h
    · rw [← h] at hα₂
      exact additive_cubic_simple_root_contra v Q ψ hψ W C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄
        hWa₁ hWa₂ hWa₃ hWa₄ b₂ b₄ (by simpa using hb₂_res) hb₄_res P₁ P₂ hne12
        x₁ y₁ h₁ hP₁ x₂ y₂ h₂ hP₂ hx₁ hy₁ hx₂ hy₂ α₁ hα₁ hα₂ hd₁ (hlift_s hS12)
    · rw [← h] at hα₃
      exact additive_cubic_simple_root_contra v Q ψ hψ W C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄
        hWa₁ hWa₂ hWa₃ hWa₄ b₂ b₄ (by simpa using hb₂_res) hb₄_res P₁ P₃ hne13
        x₁ y₁ h₁ hP₁ x₃ y₃ h₃ hP₃ hx₁ hy₁ hx₃ hy₃ α₁ hα₁ hα₃ hd₁ (hlift_s hS13)
    · rw [← h] at hα₄
      exact additive_cubic_simple_root_contra v Q ψ hψ W C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄
        hWa₁ hWa₂ hWa₃ hWa₄ b₂ b₄ (by simpa using hb₂_res) hb₄_res P₁ P₄ hne14
        x₁ y₁ h₁ hP₁ x₄ y₄ h₄ hP₄ hx₁ hy₁ hx₄ hy₄ α₁ hα₁ hα₄ hd₁ (hlift_s hS14)
    · rw [← h] at hα₃
      exact additive_cubic_simple_root_contra v Q ψ hψ W C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄
        hWa₁ hWa₂ hWa₃ hWa₄ b₂ b₄ (by simpa using hb₂_res) hb₄_res P₂ P₃ hne23
        x₂ y₂ h₂ hP₂ x₃ y₃ h₃ hP₃ hx₂ hy₂ hx₃ hy₃ α₂ hα₂ hα₃ hd₂ (hlift_s hS23)
    · rw [← h] at hα₄
      exact additive_cubic_simple_root_contra v Q ψ hψ W C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄
        hWa₁ hWa₂ hWa₃ hWa₄ b₂ b₄ (by simpa using hb₂_res) hb₄_res P₂ P₄ hne24
        x₂ y₂ h₂ hP₂ x₄ y₄ h₄ hP₄ hx₂ hy₂ hx₄ hy₄ α₂ hα₂ hα₄ hd₂ (hlift_s hS24)
    · rw [← h] at hα₄
      exact additive_cubic_simple_root_contra v Q ψ hψ W C₁ hC₁u hC₁a₁ hC₁a₂ hC₁a₃ hC₁a₄
        hWa₁ hWa₂ hWa₃ hWa₄ b₂ b₄ (by simpa using hb₂_res) hb₄_res P₃ P₄ hne34
        x₃ y₃ h₃ hP₃ x₄ y₄ h₄ hP₄ hx₃ hy₃ hx₄ hy₄ α₃ hα₃ hα₄ hd₃ (hlift_s hS34)
  -- Shift 4: P_3(T) has a multiple root in F_p => shift r by r₁ * p so ValGe a₄ ≥ 3, ValGe a₆ ≥ 4!
  obtain ⟨α_m, hPα_m, hP'α_m⟩ := hmult
  obtain ⟨r₁, hr₁_P, hr₁_P'⟩ := exists_int_cubic_mult_root v hb₂_frob hb₄_frob hb₆_frob hPα_m hP'α_m
  let S₂ : WeierstrassCurve.VariableChange ℚ := ⟨1, (r₁ : ℚ) * (p.val : ℚ), 0, 0⟩
  let C₂ : WeierstrassCurve.VariableChange ℚ := S₂ * C₁
  have hC₂u : C₂.u = 1 := by simp [C₂, S₂, WeierstrassCurve.VariableChange.mul_def, hC₁u]
  have hC₂r : C₂.r - C₀.r = (r₁ : ℚ) * (p.val : ℚ) := by
    simp [C₂, S₂, WeierstrassCurve.VariableChange.mul_def, hC₁u, hC₁r]
  have hC₂s : C₂.s = C₀.s := by simp [C₂, S₂, WeierstrassCurve.VariableChange.mul_def, hC₁u, hC₁s]
  have hC₂t : C₂.t - C₀.t = ((r₁ : ℚ) * C₀.s + (c₁ : ℚ)) * (p.val : ℚ) := by
    simp only [C₂, S₂, WeierstrassCurve.VariableChange.mul_def, hC₁u, hC₁s, Units.val_one, one_pow, mul_one, zero_add]
    linear_combination hC₁t
  have hC₂_W : C₂ • W = S₂ • (C₁ • W) := mul_smul S₂ C₁ W
  have hr₁p : ValGe v Q ψ hψ ((r₁ : Qbar) * (p.val : Qbar)) 1 := by
    simpa using valGe_mul (valGe_of_res (isUnram_intCast Q r₁) (res_intCast hψ r₁)) (valGe_prime v Q ψ hψ)
  have hC₂a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₁) 1 := by
    rw [hC₂_W]; simpa [S₂, WeierstrassCurve.variableChange_def] using hC₁a₁
  have hC₂a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₂) 1 := by
    rw [hC₂_W]
    have hdef : algebraMap ℚ Qbar (S₂ • (C₁ • W)).a₂ =
        algebraMap ℚ Qbar (C₁ • W).a₂ + 3 * ((r₁ : Qbar) * (p.val : Qbar)) := by
      generalize C₁ • W = W₁; simp [S₂, WeierstrassCurve.variableChange_def]
    rw [hdef]
    exact valGe_add hC₁a₂ (by simpa using valGe_mul (valGe_of_res (isUnram_natCast Q 3) (res_natCast hψ 3)) hr₁p)
  have hC₂a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₃) 2 := by
    rw [hC₂_W]
    have hdef : algebraMap ℚ Qbar (S₂ • (C₁ • W)).a₃ =
        algebraMap ℚ Qbar (C₁ • W).a₃ + ((r₁ : Qbar) * (p.val : Qbar)) * algebraMap ℚ Qbar (C₁ • W).a₁ := by
      generalize C₁ • W = W₁; simp [S₂, WeierstrassCurve.variableChange_def]
    rw [hdef]
    exact valGe_add hC₁a₃ (valGe_mono (valGe_mul hr₁p hC₁a₁) (by omega))
  have hC₂a₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₄) 3 := by
    rw [hC₂_W]
    apply (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 2).mpr
    have hsplit : algebraMap ℚ Qbar (S₂ • (C₁ • W)).a₄ / (p.val : Qbar) ^ 2 =
        3 * (r₁ : Qbar) ^ 2 + 2 * (algebraMap ℚ Qbar (C₁ • W).a₂ / (p.val : Qbar)) * (r₁ : Qbar) +
        algebraMap ℚ Qbar (C₁ • W).a₄ / (p.val : Qbar) ^ 2 := by
      generalize C₁ • W = W₁
      have hW₁ : (S₂ • W₁).a₄ = W₁.a₄ + 2 * ((r₁ : ℚ) * (p.val : ℚ)) * W₁.a₂ +
          3 * ((r₁ : ℚ) * (p.val : ℚ)) ^ 2 := by
        simp only [S₂, WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
          zero_mul, sub_zero]; ring
      rw [hW₁]
      simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_natCast]
      field_simp [hp_ne]; ring
    rw [hsplit, ← hr₁_P']
    exact res_add hψ (res_add hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 3)
        (res_pow hψ (res_intCast hψ r₁) 2))
      (res_mul hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) (by simpa using hb₂_res))
        (res_intCast hψ r₁))) hb₄_res
  have hC₂a₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₆) 4 := by
    rw [hC₂_W]
    apply (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 3).mpr
    have hsplit : algebraMap ℚ Qbar (S₂ • (C₁ • W)).a₆ / (p.val : Qbar) ^ 3 =
        (r₁ : Qbar) ^ 3 + (algebraMap ℚ Qbar (C₁ • W).a₂ / (p.val : Qbar)) * (r₁ : Qbar) ^ 2 +
        (algebraMap ℚ Qbar (C₁ • W).a₄ / (p.val : Qbar) ^ 2) * (r₁ : Qbar) +
        algebraMap ℚ Qbar (C₁ • W).a₆ / (p.val : Qbar) ^ 3 := by
      generalize C₁ • W = W₁
      have hW₁ : (S₂ • W₁).a₆ = W₁.a₆ + ((r₁ : ℚ) * (p.val : ℚ)) * W₁.a₄ +
          ((r₁ : ℚ) * (p.val : ℚ)) ^ 2 * W₁.a₂ + ((r₁ : ℚ) * (p.val : ℚ)) ^ 3 := by
        simp only [S₂, WeierstrassCurve.variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
          zero_mul, sub_zero]; ring
      rw [hW₁]
      simp only [map_add, map_mul, map_pow, map_intCast, map_natCast]
      field_simp [hp_ne]; ring
    rw [hsplit, ← hr₁_P]
    exact res_add hψ (res_add hψ (res_add hψ (res_pow hψ (res_intCast hψ r₁) 3)
      (res_mul hψ (by simpa using hb₂_res) (res_pow hψ (res_intCast hψ r₁) 2)))
      (res_mul hψ hb₄_res (res_intCast hψ r₁))) hb₆_res
  have hC₀s_ge0 : ValGe v Q ψ hψ (algebraMap ℚ Qbar C₀.s) 0 := by
    obtain ⟨ms, hms⟩ := hC₀s_int
    rw [hms, map_intCast]; exact valGe_of_res (isUnram_intCast Q ms) (res_intCast hψ ms)
  have hC₂_compat : ∀ x y,
      (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
       ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) ↔
      (ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
       ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1) :=
    hsing_compat C₂ hC₂u (by rw [hC₂r, map_mul, map_intCast, map_natCast]; exact hr₁p) hC₂s
      (by rw [hC₂t, map_mul, map_add, map_mul, map_intCast, map_intCast, map_natCast]
          have h0 : ValGe v Q ψ hψ ((r₁ : Qbar) * algebraMap ℚ Qbar C₀.s + (c₁ : Qbar)) 0 :=
            valGe_add (by simpa using valGe_mul (valGe_of_res (isUnram_intCast Q r₁) (res_intCast hψ r₁)) hC₀s_ge0)
              (valGe_of_res (isUnram_intCast Q c₁) (res_intCast hψ c₁))
          simpa using valGe_mul h0 (valGe_prime v Q ψ hψ))
  -- CASE 5 (Type I_n*, n ≥ 1): if ¬ ValGe (C₂ • W).a₂ 2 (so uval a₂ = 1), use our 3-line A/B trick!
  by_cases hC₂a₂_2 : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₂ • W).a₂) 2
  swap
  · obtain ⟨b₂', hb₂'_res, _⟩ := res_rat_div_pow_frob v Q ψ hψ (C₂ • W).a₂ 1 hC₂a₂
    rw [pow_one] at hb₂'_res
    have hb₂'_ne : b₂' ≠ 0 := by
      intro h0; apply hC₂a₂_2
      apply (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 1).mpr
      rw [pow_one]; rwa [← h0]
    have hb₄'_0 : resRel Q ψ (algebraMap ℚ Qbar (C₂ • W).a₄ / (p.val : Qbar) ^ 2) 0 :=
      (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 2).mp hC₂a₄
    have hb₆'_0 : resRel Q ψ (algebraMap ℚ Qbar (C₂ • W).a₆ / (p.val : Qbar) ^ 3) 0 :=
      (valGe_succ_iff_div_res_zero v Q ψ hψ (isUnram_algebraMap Q _) 3).mp hC₂a₆
    -- Define A = {P ∈ sing | ¬ ValGe (x - C₂.r) 2} and B = {P ∈ sing | ValGe (x - C₂.r) 2}
    let inA (P : (W.toAffine.baseChange Qbar).Point) : Prop :=
      ∃ x y h, P = Affine.Point.some x y h ∧
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
        ¬ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 2 ∧
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1
    let inB (P : (W.toAffine.baseChange Qbar).Point) : Prop :=
      ∃ x y h, P = Affine.Point.some x y h ∧
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 2 ∧
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1
    -- Fact A: NO two points in A can have singular difference!
    have hFactA : ∀ P A, inA P → inA A →
        ¬ (∃ x y h, P - A = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1) := by
      rintro P A ⟨xP, yP, hP, hPe, hxP1, hxPn2, hyP1⟩ ⟨xA, yA, hA, hAe, hxA1, hxAn2, hyA1⟩ hsPA
      have hPA_ne : P ≠ A := by
        obtain ⟨x, y, h, he, _⟩ := hsPA
        rintro rfl; rw [sub_self] at he; cases he
      have hyP2 := hy_ge2_of_C C₂ hC₂u hC₂a₁ hC₂a₂ hC₂a₃ (valGe_mono hC₂a₄ (by omega))
        (valGe_mono hC₂a₆ (by omega)) xP yP hP hxP1 hyP1
      have hyA2 := hy_ge2_of_C C₂ hC₂u hC₂a₁ hC₂a₂ hC₂a₃ (valGe_mono hC₂a₄ (by omega))
        (valGe_mono hC₂a₆ (by omega)) xA yA hA hxA1 hyA1
      -- Both xP'/p and xA'/p have residue -b₂' (since α^2 * (α + b₂') = 0 and α ≠ 0)!
      have hres_neg_b2 : ∀ (x y : Qbar) (hns : (W.toAffine.baseChange Qbar).Nonsingular x y)
          (hx1 : ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1)
          (hxn2 : ¬ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 2)
          (hy2 : ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 2),
          resRel Q ψ ((x - algebraMap ℚ Qbar C₂.r) / (p.val : Qbar)) (-b₂') := by
        intro x y hns hx1 hxn2 hy2
        set x' := x - algebraMap ℚ Qbar C₂.r
        set y' := y - algebraMap ℚ Qbar C₂.s * x' - algebraMap ℚ Qbar C₂.t
        obtain ⟨α, hα⟩ := exists_res_div_pow v Q ψ hψ hx1
        rw [pow_one] at hα
        have hα_ne0 : α ≠ 0 := by
          intro h0; apply hxn2
          apply (valGe_succ_iff_div_res_zero v Q ψ hψ hx1.1 1).mpr
          rw [pow_one]; rwa [← h0]
        have heq := hshift_eq C₂ hC₂u x y hns
        have hlhs_ge4 : ValGe v Q ψ hψ (x' ^ 3 + ((C₂ • W).baseChange Qbar).a₂ * x' ^ 2 +
            ((C₂ • W).baseChange Qbar).a₄ * x' + ((C₂ • W).baseChange Qbar).a₆) 4 := by
          rw [← heq]
          exact valGe_add (valGe_add (valGe_mono (valGe_pow hy2 2) (by omega))
            (valGe_mono (valGe_mul (valGe_mul hC₂a₁ hx1) hy2) (by omega)))
            (valGe_mono (valGe_mul hC₂a₃ hy2) (by omega))
        have hres0 := (valGe_succ_iff_div_res_zero v Q ψ hψ hlhs_ge4.1 3).mp hlhs_ge4
        have hsplit : (x' ^ 3 + ((C₂ • W).baseChange Qbar).a₂ * x' ^ 2 +
            ((C₂ • W).baseChange Qbar).a₄ * x' + ((C₂ • W).baseChange Qbar).a₆) / (p.val : Qbar) ^ 3 =
            (x' / (p.val : Qbar)) ^ 3 + (((C₂ • W).baseChange Qbar).a₂ / (p.val : Qbar)) * (x' / (p.val : Qbar)) ^ 2 +
            (((C₂ • W).baseChange Qbar).a₄ / (p.val : Qbar) ^ 2) * (x' / (p.val : Qbar)) +
            ((C₂ • W).baseChange Qbar).a₆ / (p.val : Qbar) ^ 3 := by field_simp [hp_ne]
        rw [hsplit] at hres0
        have hlhs := res_add hψ (res_add hψ (res_add hψ (res_pow hψ hα 3)
          (res_mul hψ hb₂'_res (res_pow hψ hα 2))) (res_mul hψ hb₄'_0 hα)) hb₆'_0
        have hcub : α ^ 3 + b₂' * α ^ 2 + 0 * α + 0 = 0 := res_unique hψ hlhs hres0
        have hfac : α ^ 2 * (α + b₂') = 0 := by linear_combination hcub
        have hα_eq : α = -b₂' := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hα_ne0))
        rwa [← hα_eq]
      have hαP := hres_neg_b2 xP yP hP hxP1 hxPn2 hyP2
      have hαA := hres_neg_b2 xA yA hA hxA1 hxAn2 hyA2
      have hder_ne : 3 * (-b₂') ^ 2 + 2 * b₂' * (-b₂') + 0 ≠ 0 := by
        have : 3 * (-b₂') ^ 2 + 2 * b₂' * (-b₂') + 0 = b₂' ^ 2 := by ring
        rw [this]; exact pow_ne_zero 2 hb₂'_ne
      exact additive_cubic_simple_root_contra v Q ψ hψ W C₂ hC₂u hC₂a₁ hC₂a₂ hC₂a₃
        (valGe_mono hC₂a₄ (by omega)) hWa₁ hWa₂ hWa₃ hWa₄ b₂' 0 hb₂'_res hb₄'_0
        P A hPA_ne xP yP hP hPe xA yA hA hAe hxP1 hyP2 hxA1 hyA2 (-b₂') hαP hαA hder_ne hsPA
    -- Fact B: If P, A ∈ B and P - A ∈ sing, then P - A ∈ A!
    have hFactB : ∀ P A, inB P → inB A →
        (∃ x y h, P - A = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1) →
        inA (P - A) := by
      rintro P A ⟨xP, yP, hP, hPe, hxP2, hyP1⟩ ⟨xA, yA, hA, hAe, hxA2, hyA1⟩ ⟨xD, yD, hD, hDe, hxD1, hyD1⟩
      have hPA_ne : P ≠ A := by rintro rfl; rw [sub_self] at hDe; cases hDe
      obtain ⟨lam', hlam', hxD_eq, _, _⟩ := additive_chord_eqs v Q ψ hψ W C₂ hC₂u hC₂a₁ hC₂a₂
        (valGe_mono hC₂a₃ (by omega)) hWa₁ hWa₂ hWa₃ hWa₄
        P A hPA_ne xP yP hP hPe xA yA hA hAe xD yD hD hDe
        (valGe_mono hxP2 (by omega)) hyP1 (valGe_mono hxA2 (by omega)) hyA1 hxD1
      refine ⟨xD, yD, hD, hDe, hxD1, ?_, hyD1⟩
      intro hxD2
      apply hC₂a₂_2
      have : algebraMap ℚ Qbar (C₂ • W).a₂ =
          lam' ^ 2 + ((C₂ • W).baseChange Qbar).a₁ * lam' - (xP - algebraMap ℚ Qbar C₂.r) -
          (xA - algebraMap ℚ Qbar C₂.r) - (xD - algebraMap ℚ Qbar C₂.r) := by
        change ((C₂ • W).baseChange Qbar).a₂ = _; linear_combination hxD_eq
      rw [this]
      exact valGe_sub (valGe_sub (valGe_sub (valGe_add (valGe_pow hlam' 2)
        (valGe_mul hC₂a₁ hlam')) hxP2) hxA2) hxD2
    -- Fact C: 3 points in B cannot have all 3 pairwise differences in sing!
    have hNo3B : ∀ Q₁ Q₂ Q₃, inB Q₁ → inB Q₂ → inB Q₃ →
        (∃ x y h, Q₁ - Q₂ = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1) →
        (∃ x y h, Q₁ - Q₃ = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1) →
        (∃ x y h, Q₂ - Q₃ = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1) →
        False := by
      intro Q₁ Q₂ Q₃ hB1 hB2 hB3 h12 h13 h23
      have hA12 : inA (Q₁ - Q₂) := hFactB Q₁ Q₂ hB1 hB2 h12
      have hA13 : inA (Q₁ - Q₃) := hFactB Q₁ Q₃ hB1 hB3 h13
      apply hFactA (Q₁ - Q₂) (Q₁ - Q₃) hA12 hA13
      have hdiff_eq : (Q₁ - Q₂) - (Q₁ - Q₃) = -(Q₂ - Q₃) := by abel
      rw [hdiff_eq]
      obtain ⟨x, y, h, he, hx, _⟩ := h23
      refine ⟨x, (W.toAffine.baseChange Qbar).negY x y, (Affine.nonsingular_neg ..).mpr h, ?_, hx⟩
      rw [he]; rfl
    -- Partition each of P₁, P₂, P₃, P₄ into A ∪ B; at most 1 in A => at least 3 in B => contradiction!
    have hpart : ∀ {P : (W.toAffine.baseChange Qbar).Point},
        (∃ x y h, P = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) →
        inA P ∨ inB P := by
      rintro P ⟨x, y, h, he, hx₀, hy₀⟩
      have ⟨hx1, hy1⟩ := (hC₂_compat x y).mp ⟨hx₀, hy₀⟩
      by_cases hx2 : ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 2
      · exact Or.inr ⟨x, y, h, he, hx2, hy1⟩
      · exact Or.inl ⟨x, y, h, he, hx1, hx2, hy1⟩
    have htr : ∀ {P : (W.toAffine.baseChange Qbar).Point},
        (∃ x y h, P = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) →
        ∃ x y h, P = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1 := by
      rintro P ⟨x, y, h, he, hx₀, hy₀⟩
      have ⟨hx1, hy1⟩ := (hC₂_compat x y).mp ⟨hx₀, hy₀⟩
      exact ⟨x, y, h, he, hx1, hy1⟩
    have htr1 : ∀ {P : (W.toAffine.baseChange Qbar).Point},
        (∃ x y h, P = Affine.Point.some x y h ∧
          ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
          ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1) →
        ∃ x y h, P = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 := by
      rintro P h; obtain ⟨x, y, hns, he, hx, _⟩ := htr h; exact ⟨x, y, hns, he, hx⟩
    rcases hpart hS₁ with hA1 | hB1 <;> rcases hpart hS₂ with hA2 | hB2 <;>
      rcases hpart hS₃ with hA3 | hB3 <;> rcases hpart hS₄ with hA4 | hB4
    · exact hFactA P₁ P₂ hA1 hA2 (htr1 hS12)
    · exact hFactA P₁ P₂ hA1 hA2 (htr1 hS12)
    · exact hFactA P₁ P₂ hA1 hA2 (htr1 hS12)
    · exact hFactA P₁ P₂ hA1 hA2 (htr1 hS12)
    · exact hFactA P₁ P₃ hA1 hA3 (htr1 hS13)
    · exact hFactA P₁ P₃ hA1 hA3 (htr1 hS13)
    · exact hFactA P₁ P₄ hA1 hA4 (htr1 hS14)
    · exact hNo3B P₂ P₃ P₄ hB2 hB3 hB4 (htr hS23) (htr hS24) (htr hS34)
    · exact hFactA P₂ P₃ hA2 hA3 (htr1 hS23)
    · exact hFactA P₂ P₃ hA2 hA3 (htr1 hS23)
    · exact hFactA P₂ P₄ hA2 hA4 (htr1 hS24)
    · exact hNo3B P₁ P₃ P₄ hB1 hB3 hB4 (htr hS13) (htr hS14) (htr hS34)
    · exact hFactA P₃ P₄ hA3 hA4 (htr1 hS34)
    · exact hNo3B P₁ P₂ P₄ hB1 hB2 hB4 (htr hS12) (htr hS14) (htr hS24)
    · exact hNo3B P₁ P₂ P₃ hB1 hB2 hB3 (htr hS12) (htr hS13) (htr hS23)
    · exact hNo3B P₁ P₂ P₃ hB1 hB2 hB3 (htr hS12) (htr hS13) (htr hS23)
  -- NOW WE HAVE: ValGe a₁ ≥ 1, ValGe a₂ ≥ 2, ValGe a₃ ≥ 2, ValGe a₄ ≥ 3, ValGe a₆ ≥ 4 on C₂!
  -- Every singular point now has ValGe x' ≥ 2 AND ValGe y' ≥ 2!
  have hxy_ge2 : ∀ (C : WeierstrassCurve.VariableChange ℚ), C.u = 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₁) 1 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₂) 2 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₃) 2 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₄) 3 →
      ValGe v Q ψ hψ (algebraMap ℚ Qbar (C • W).a₆) 4 →
      ∀ (x y : Qbar), (W.toAffine.baseChange Qbar).Nonsingular x y →
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 1 →
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 1 →
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C.r) 2 ∧
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C.s * (x - algebraMap ℚ Qbar C.r) - algebraMap ℚ Qbar C.t) 2 := by
    intro C hCu ha1 ha2 ha3 ha4 ha6 x y hns hx1 hy1
    have hy2 := hy_ge2_of_C C hCu ha1 (valGe_mono ha2 (by omega)) ha3 (valGe_mono ha4 (by omega))
      (valGe_mono ha6 (by omega)) x y hns hx1 hy1
    set x' := x - algebraMap ℚ Qbar C.r
    set y' := y - algebraMap ℚ Qbar C.s * x' - algebraMap ℚ Qbar C.t
    have heq := hshift_eq C hCu x y hns
    have hx3_ge4 : ValGe v Q ψ hψ (x' ^ 3) 4 := by
      have : x' ^ 3 = y' ^ 2 + ((C • W).baseChange Qbar).a₁ * x' * y' +
          ((C • W).baseChange Qbar).a₃ * y' - ((C • W).baseChange Qbar).a₂ * x' ^ 2 -
          ((C • W).baseChange Qbar).a₄ * x' - ((C • W).baseChange Qbar).a₆ := by
        linear_combination -heq
      rw [this]
      exact valGe_sub (valGe_sub (valGe_sub (valGe_add (valGe_add (valGe_pow hy2 2)
        (valGe_mono (valGe_mul (valGe_mul ha1 hx1) hy2) (by omega)))
        (valGe_mono (valGe_mul ha3 hy2) (by omega)))
        (valGe_mono (valGe_mul ha2 (valGe_pow hx1 2)) (by omega)))
        (valGe_mono (valGe_mul ha4 hx1) (by omega))) ha6
    refine ⟨⟨hx1.1, ?_⟩, hy2⟩
    by_cases hx0 : x' = 0
    · exact Or.inl hx0
    · right
      have hge4 := hx3_ge4.2.resolve_left (pow_ne_zero 3 hx0)
      have hv3 : uval v Q ψ hψ (x' ^ 3) = 3 * uval v Q ψ hψ x' := by
        rw [pow_succ, sq, uval_mul v Q ψ hψ (isUnram_mul hx1.1 hx1.1) (mul_ne_zero hx0 hx0) hx1.1 hx0,
          uval_mul v Q ψ hψ hx1.1 hx0 hx1.1 hx0]; omega
      rw [hv3] at hge4; omega
  -- CASES 6–9 (Types IV*, III*, II* + IsMinimal contradiction): hand off to stage 3 on C₂!
  have hlift2_full : ∀ {P : (W.toAffine.baseChange Qbar).Point}, sing P →
      ∃ x y h, P = Affine.Point.some x y h ∧
        ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 ∧
        ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₂.s * (x - algebraMap ℚ Qbar C₂.r) - algebraMap ℚ Qbar C₂.t) 1 := by
    rintro P ⟨x, y, h, he, hx, hy⟩
    have ⟨hx', hy'⟩ := (hC₂_compat x y).mp ⟨hx, hy⟩
    exact ⟨x, y, h, he, hx', hy'⟩
  have hlift2_x : ∀ {P : (W.toAffine.baseChange Qbar).Point}, sing P →
      ∃ x y h, P = Affine.Point.some x y h ∧ ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₂.r) 1 := by
    rintro P hP; obtain ⟨x, y, h, he, hx, _⟩ := hlift2_full hP; exact ⟨x, y, h, he, hx⟩
  exact additive_no_four_singular_stage3 v Q ψ hψ W hW hWm hWa₁ hWa₂ hWa₃ hWa₄
    C₂ hC₂u hC₂a₁ hC₂a₂_2 hC₂a₃ hC₂a₄ hC₂a₆ hxy_ge2 hshift_eq
    P₁ P₂ P₃ hne12 hne13 hne23 (hlift2_full hS₁) (hlift2_full hS₂) (hlift2_full hS₃)
    (hlift2_x hS12) (hlift2_x hS13) (hlift2_x hS23)

private lemma add_comp_main
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (E : WeierstrassCurve ℚ) (_hE : E.IsElliptic)
    (_hg : ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ))
    (hc : (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
      (v.adicCompletionIntegers ℚ)).c₄ = 0)
    (W : WeierstrassCurve ℚ) (hW : W.IsElliptic)
    (hWm : (W.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ))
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
    ∃ L : List (W.toAffine.baseChange Qbar).Point, L.length ≤ 4 ∧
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
  · refine ⟨[0], by simp, fun P hP => ⟨0, List.mem_singleton_self 0, by simpa only [sub_zero] using hall P hP⟩⟩
  push Not at hall
  obtain ⟨P₀, _, hP₀_ng⟩ := hall
  dsimp only [good] at hP₀_ng; push Not at hP₀_ng
  obtain ⟨xP₀, yP₀, hP₀_ns, u₀, w₀, _, hxP₀_res, hyP₀_res, hsing₀⟩ := hP₀_ng
  have ha₁_res : resRel Q ψ WQ.a₁ DK.a₁ := res_of_cres v Q ψ hψ c1
  have ha₂_res : resRel Q ψ WQ.a₂ DK.a₂ := res_of_cres v Q ψ hψ c2
  have ha₃_res : resRel Q ψ WQ.a₃ DK.a₃ := res_of_cres v Q ψ hψ c3
  have ha₄_res : resRel Q ψ WQ.a₄ DK.a₄ := res_of_cres v Q ψ hψ c4
  have ha₆_res : resRel Q ψ WQ.a₆ DK.a₆ := res_of_cres v Q ψ hψ c6
  have ha₁_ge : ValGe v Q ψ hψ WQ.a₁ 0 := valGe_of_res (isUnram_algebraMap Q W.a₁) ha₁_res
  have ha₂_ge : ValGe v Q ψ hψ WQ.a₂ 0 := valGe_of_res (isUnram_algebraMap Q W.a₂) ha₂_res
  have ha₃_ge : ValGe v Q ψ hψ WQ.a₃ 0 := valGe_of_res (isUnram_algebraMap Q W.a₃) ha₃_res
  have ha₄_ge : ValGe v Q ψ hψ WQ.a₄ 0 := valGe_of_res (isUnram_algebraMap Q W.a₄) ha₄_res
  have h0_eq : DK.toAffine.Equation u₀ w₀ := by
    rw [Affine.equation_iff]
    have hweq := hP₀_ns.left; rw [Affine.equation_iff] at hweq
    have hL := res_add hψ (res_add hψ (res_pow hψ hyP₀_res 2)
      (res_mul hψ (res_mul hψ ha₁_res hxP₀_res) hyP₀_res)) (res_mul hψ ha₃_res hyP₀_res)
    have hR := res_add hψ (res_add hψ (res_add hψ (res_pow hψ hxP₀_res 3)
      (res_mul hψ ha₂_res (res_pow hψ hxP₀_res 2))) (res_mul hψ ha₄_res hxP₀_res)) ha₆_res
    change resRel Q ψ (yP₀ ^ 2 + WQ.a₁ * xP₀ * yP₀ + WQ.a₃ * yP₀) _ at hL
    change resRel Q ψ (xP₀ ^ 3 + WQ.a₂ * xP₀ ^ 2 + WQ.a₄ * xP₀ + WQ.a₆) _ at hR
    rw [hweq] at hL; exact res_unique hψ hL hR
  have h0_der : DK.a₁ * w₀ - (3 * u₀ ^ 2 + 2 * DK.a₂ * u₀ + DK.a₄) = 0 ∧ 2 * w₀ + DK.a₁ * u₀ + DK.a₃ = 0 := by
    rw [Affine.nonsingular_iff', not_and_or] at hsing₀
    rcases hsing₀ with hne | hd
    · exact (hne h0_eq).elim
    · push Not at hd; exact hd
  -- Lift the unique singular point (u₀, w₀) to integers (r₀, t₀) ∈ ℤ²!
  obtain ⟨r₀, t₀, hr₀_eq, ht₀_eq⟩ := singular_frob_int v D h0_eq hsing₀
  -- Shift 1: C_rt = ⟨1, r₀, 0, t₀⟩ moves (u₀, w₀) to (0, 0); compute b₂' = a₁'^2 + 4 a₂' ≡ 0 mod p!
  let C_rt : WeierstrassCurve.VariableChange ℚ := ⟨1, (r₀ : ℚ), 0, (t₀ : ℚ)⟩
  have hDK_c₄ : DK.c₄ = 0 := by
    rw [show DK.c₄ = algebraMap k kbar D.c₄ from WeierstrassCurve.map_c₄ D (algebraMap k kbar), hc, map_zero]
  have hb₂_0 : DK.a₁ ^ 2 + 4 * (DK.a₂ + 3 * u₀) = 0 := by
    have h1 : DK.a₄ - DK.a₁ * w₀ + 2 * DK.a₂ * u₀ + 3 * u₀ ^ 2 = 0 := by linear_combination -h0_der.1
    have h2 : DK.a₃ + DK.a₁ * u₀ + 2 * w₀ = 0 := by linear_combination h0_der.2
    have hsq : (DK.a₁ ^ 2 + 4 * (DK.a₂ + 3 * u₀)) ^ 2 =
        DK.c₄ + 24 * (2 * (DK.a₄ - DK.a₁ * w₀ + 2 * DK.a₂ * u₀ + 3 * u₀ ^ 2) +
          DK.a₁ * (DK.a₃ + DK.a₁ * u₀ + 2 * w₀)) := by
      dsimp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rw [hDK_c₄, h1, h2] at hsq
    exact eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hsq)
  -- Shift 2: find s₀ ∈ ℤ so that a₁' + 2 s₀ ≡ 0 and a₂' - s₀ a₁' - s₀² ≡ 0 mod p!
  have ha₁_frob : DK.a₁ ^ (primesEquiv v).val = DK.a₁ := by
    rw [show DK.a₁ = algebraMap k kbar D.a₁ from rfl, ← map_pow, frob_residueField v]
  have ha₂'_frob : (DK.a₂ + 3 * u₀) ^ (primesEquiv v).val = DK.a₂ + 3 * u₀ := by
    have : DK.a₂ + 3 * u₀ = algebraMap k kbar (D.a₂ + 3 * (r₀ : k)) := by
      rw [map_add, map_mul, map_ofNat, map_intCast, hr₀_eq]; rfl
    rw [this, ← map_pow, frob_residueField v]
  obtain ⟨s₀, hs₀_1, hs₀_2⟩ := exists_int_double_quad_root v ha₁_frob ha₂'_frob hb₂_0
  let C₀ : WeierstrassCurve.VariableChange ℚ := ⟨1, (r₀ : ℚ), (s₀ : ℚ), (t₀ : ℚ)⟩
  -- Check all 5 coefficients of C₀ • W have ValGe ≥ 1!
  have hC₀_a₁ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₁) 1 := by
    rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_algebraMap Q _)]
    have hdef : algebraMap ℚ Qbar (C₀ • W).a₁ = WQ.a₁ + 2 * (s₀ : Qbar) := by
      simp [C₀, WQ, WeierstrassCurve.variableChange_def]
    rw [hdef, ← hs₀_1]
    exact res_add hψ ha₁_res (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) (res_intCast hψ s₀))
  have hC₀_a₂ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₂) 1 := by
    rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_algebraMap Q _)]
    have hdef : algebraMap ℚ Qbar (C₀ • W).a₂ =
        (WQ.a₂ + 3 * (r₀ : Qbar)) - (s₀ : Qbar) * WQ.a₁ - (s₀ : Qbar) ^ 2 := by
      simp [C₀, WQ, WeierstrassCurve.variableChange_def]; ring
    rw [hdef, ← hs₀_2]
    have ha₂' : resRel Q ψ (WQ.a₂ + 3 * (r₀ : Qbar)) (DK.a₂ + 3 * u₀) := by
      rw [← hr₀_eq]
      exact res_add hψ ha₂_res (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 3) (res_intCast hψ r₀))
    exact res_sub hψ (res_sub hψ ha₂' (res_mul hψ (res_intCast hψ s₀) ha₁_res)) (res_pow hψ (res_intCast hψ s₀) 2)
  have hC₀_a₃ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₃) 1 := by
    rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_algebraMap Q _)]
    have hdef : algebraMap ℚ Qbar (C₀ • W).a₃ = 2 * (t₀ : Qbar) + WQ.a₁ * (r₀ : Qbar) + WQ.a₃ := by
      simp [C₀, WQ, WeierstrassCurve.variableChange_def]; ring
    rw [hdef, ← h0_der.2, ← hr₀_eq, ← ht₀_eq]
    exact res_add hψ (res_add hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) (res_intCast hψ t₀))
      (res_mul hψ ha₁_res (res_intCast hψ r₀))) ha₃_res
  have hC₀_a₄ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₄) 1 := by
    rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_algebraMap Q _)]
    have hdef : algebraMap ℚ Qbar (C₀ • W).a₄ =
        -(WQ.a₁ * (t₀ : Qbar) - (3 * (r₀ : Qbar) ^ 2 + 2 * WQ.a₂ * (r₀ : Qbar) + WQ.a₄)) -
        (s₀ : Qbar) * (2 * (t₀ : Qbar) + WQ.a₁ * (r₀ : Qbar) + WQ.a₃) := by
      simp [C₀, WQ, WeierstrassCurve.variableChange_def]; ring
    rw [hdef]
    have h1 : resRel Q ψ (WQ.a₁ * (t₀ : Qbar) - (3 * (r₀ : Qbar) ^ 2 + 2 * WQ.a₂ * (r₀ : Qbar) + WQ.a₄)) 0 := by
      rw [← h0_der.1, ← hr₀_eq, ← ht₀_eq]
      exact res_sub hψ (res_mul hψ ha₁_res (res_intCast hψ t₀))
        (res_add hψ (res_add hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 3) (res_pow hψ (res_intCast hψ r₀) 2))
          (res_mul hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) ha₂_res) (res_intCast hψ r₀))) ha₄_res)
    have h2 : resRel Q ψ (2 * (t₀ : Qbar) + WQ.a₁ * (r₀ : Qbar) + WQ.a₃) 0 := by
      rw [← h0_der.2, ← hr₀_eq, ← ht₀_eq]
      exact res_add hψ (res_add hψ (res_mul hψ (by simpa only [Nat.cast_ofNat] using res_natCast hψ 2) (res_intCast hψ t₀))
        (res_mul hψ ha₁_res (res_intCast hψ r₀))) ha₃_res
    simpa only [neg_zero, mul_zero, sub_zero] using res_sub hψ (res_neg h1) (res_mul hψ (res_intCast hψ s₀) h2)
  have hC₀_a₆ : ValGe v Q ψ hψ (algebraMap ℚ Qbar (C₀ • W).a₆) 1 := by
    rw [valGe_one_iff_res_zero v Q ψ hψ (isUnram_algebraMap Q _)]
    have hdef : algebraMap ℚ Qbar (C₀ • W).a₆ =
        WQ.a₆ + WQ.a₄ * (r₀ : Qbar) + WQ.a₂ * (r₀ : Qbar) ^ 2 + (r₀ : Qbar) ^ 3 -
        (t₀ : Qbar) ^ 2 - WQ.a₁ * (r₀ : Qbar) * (t₀ : Qbar) - WQ.a₃ * (t₀ : Qbar) := by
      simp [C₀, WQ, WeierstrassCurve.variableChange_def]; ring
    have h0_sub : DK.a₆ + DK.a₄ * u₀ + DK.a₂ * u₀ ^ 2 + u₀ ^ 3 - w₀ ^ 2 -
        DK.a₁ * u₀ * w₀ - DK.a₃ * w₀ = 0 := by
      rw [Affine.equation_iff] at h0_eq; linear_combination -h0_eq
    rw [hdef, ← h0_sub, ← hr₀_eq, ← ht₀_eq]
    exact res_sub hψ (res_sub hψ (res_sub hψ (res_add hψ (res_add hψ (res_add hψ ha₆_res
      (res_mul hψ ha₄_res (res_intCast hψ r₀))) (res_mul hψ ha₂_res (res_pow hψ (res_intCast hψ r₀) 2)))
      (res_pow hψ (res_intCast hψ r₀) 3)) (res_pow hψ (res_intCast hψ t₀) 2))
      (res_mul hψ (res_mul hψ ha₁_res (res_intCast hψ r₀)) (res_intCast hψ t₀))) (res_mul hψ ha₃_res (res_intCast hψ t₀))
  -- Equivalence: for any inertia-fixed P, ¬ good P ↔ sing P!
  let sing := fun P : (W.toAffine.baseChange Qbar).Point =>
    ∃ (x y : Qbar) (h : (W.toAffine.baseChange Qbar).Nonsingular x y),
      P = Affine.Point.some x y h ∧
      ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 ∧
      ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1
  have hsing_of_ng : ∀ P, fix P → ¬ good P → sing P := by
    intro P hP_fix hP_ng
    dsimp only [good] at hP_ng; push Not at hP_ng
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
      rw [hweq] at hL; exact res_unique hψ hL hR
    have ⟨hu, hw⟩ := nodal_unique_singular DK h0_eq hsing₀ h_eq hsing
    have hx' : ValGe v Q ψ hψ (x - algebraMap ℚ Qbar C₀.r) 1 := by
      have hcr : algebraMap ℚ Qbar C₀.r = (r₀ : Qbar) := by simp [C₀]
      rw [hcr, valGe_one_iff_res_zero v Q ψ hψ (isUnram_sub hxy_u.1 (isUnram_intCast Q r₀))]
      have hr : resRel Q ψ (r₀ : Qbar) u := (hu.trans hr₀_eq.symm).symm ▸ res_intCast hψ r₀
      simpa using res_sub hψ hx_res hr
    have hy0' : ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.t) 1 := by
      have hct : algebraMap ℚ Qbar C₀.t = (t₀ : Qbar) := by simp [C₀]
      rw [hct, valGe_one_iff_res_zero v Q ψ hψ (isUnram_sub hxy_u.2 (isUnram_intCast Q t₀))]
      have ht : resRel Q ψ (t₀ : Qbar) w := (hw.trans ht₀_eq.symm).symm ▸ res_intCast hψ t₀
      simpa using res_sub hψ hy_res ht
    have hy' : ValGe v Q ψ hψ (y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t) 1 := by
      have : y - algebraMap ℚ Qbar C₀.s * (x - algebraMap ℚ Qbar C₀.r) - algebraMap ℚ Qbar C₀.t =
          (y - algebraMap ℚ Qbar C₀.t) - (s₀ : Qbar) * (x - algebraMap ℚ Qbar C₀.r) := by
        simp [C₀]; ring
      rw [this]
      exact valGe_sub hy0' (by simpa using valGe_mul (valGe_of_res (isUnram_intCast Q s₀) (res_intCast hψ s₀)) hx')
    exact ⟨x, y, hns, hP_eq, hx', hy'⟩
  have hfix_sub : ∀ P₁ P₂, fix P₁ → fix P₂ → fix (P₁ - P₂) := by
    intro P₁ P₂ h1 h2 τ hτ
    rw [map_sub, h1 τ hτ, h2 τ hτ]
  have hno4 := additive_no_four_singular v Q ψ hψ W hW hWm ha₁_ge ha₂_ge ha₃_ge ha₄_ge
    C₀ rfl ⟨r₀, rfl⟩ ⟨s₀, rfl⟩ ⟨t₀, rfl⟩ hC₀_a₁ hC₀_a₂ hC₀_a₃ hC₀_a₄ hC₀_a₆
  -- Greedy 4-element representative list construction!
  -- Step 1: pick P₁ with fix P₁ and ¬ good P₁
  by_cases h1 : ∀ P, fix P → good P
  · exact ⟨[0], by simp, fun P hP => ⟨0, List.mem_singleton_self 0, by simpa using h1 P hP⟩⟩
  push Not at h1
  obtain ⟨P₁, hP₁_fix, hP₁_ng⟩ := h1
  -- Step 2: check if [0, P₁] covers all fix points
  by_cases h2 : ∀ P, fix P → good P ∨ good (P - P₁)
  · refine ⟨[0, P₁], by simp, fun P hP => ?_⟩
    rcases h2 P hP with hg0 | hg1
    · exact ⟨0, by simp, by simpa using hg0⟩
    · exact ⟨P₁, by simp, hg1⟩
  push Not at h2
  obtain ⟨P₂, hP₂_fix, hP₂_ng, hP₂1_ng⟩ := h2
  -- Step 3: check if [0, P₁, P₂] covers all fix points
  by_cases h3 : ∀ P, fix P → good P ∨ good (P - P₁) ∨ good (P - P₂)
  · refine ⟨[0, P₁, P₂], by simp, fun P hP => ?_⟩
    rcases h3 P hP with hg0 | hg1 | hg2
    · exact ⟨0, by simp, by simpa using hg0⟩
    · exact ⟨P₁, by simp, hg1⟩
    · exact ⟨P₂, by simp, hg2⟩
  push Not at h3
  obtain ⟨P₃, hP₃_fix, hP₃_ng, hP₃1_ng, hP₃2_ng⟩ := h3
  -- Step 4: [0, P₁, P₂, P₃] MUST cover every fix point P (otherwise P, P₃, P₂, P₁ violate hno4)!
  refine ⟨[0, P₁, P₂, P₃], by simp, fun P hP => ?_⟩
  by_cases hg0 : good P
  · exact ⟨0, by simp, by simpa using hg0⟩
  by_cases hg1 : good (P - P₁)
  · exact ⟨P₁, by simp, hg1⟩
  by_cases hg2 : good (P - P₂)
  · exact ⟨P₂, by simp, hg2⟩
  by_cases hg3 : good (P - P₃)
  · exact ⟨P₃, by simp, hg3⟩
  exfalso
  exact hno4 ⟨P, P₃, P₂, P₁,
    hsing_of_ng P hP hg0,
    hsing_of_ng P₃ hP₃_fix hP₃_ng,
    hsing_of_ng P₂ hP₂_fix hP₂_ng,
    hsing_of_ng P₁ hP₁_fix hP₁_ng,
    hsing_of_ng (P - P₃) (hfix_sub P P₃ hP hP₃_fix) hg3,
    hsing_of_ng (P - P₂) (hfix_sub P P₂ hP hP₂_fix) hg2,
    hsing_of_ng (P - P₁) (hfix_sub P P₁ hP hP₁_fix) hg1,
    hsing_of_ng (P₃ - P₂) (hfix_sub P₃ P₂ hP₃_fix hP₂_fix) hP₃2_ng,
    hsing_of_ng (P₃ - P₁) (hfix_sub P₃ P₁ hP₃_fix hP₁_fix) hP₃1_ng,
    hsing_of_ng (P₂ - P₁) (hfix_sub P₂ P₁ hP₂_fix hP₁_fix) hP₂1_ng⟩

end OMA.HasseWeil_AddComp_Proof

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro v Q ψ hψ E hE R k hg D hc cres W hW hWm c1 c2 c3 c4 c6 res fix good
  exact OMA.HasseWeil_AddComp_Proof.add_comp_main v Q ψ hψ E hE hg hc W hW hWm c1 c2 c3 c4 c6
