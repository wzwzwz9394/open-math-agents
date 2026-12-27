import OMAReductions.R_mo_514726_R1
import Mathlib

-- Proof of step H3 of reduction mo-514726.R1 (Unit-Ideal Jacobian Lifting Theorem)
-- Credit: @bigdegenenergy

namespace OMA.P_mo_514726_R1_H3

open OMA.S_mo_514726 OMA.R_mo_514726_R1

private noncomputable def jacV0 (S : Type) [Group S] (p : ℕ) (x h₁ h₂ : S) :
    MonoidAlgebra (ZMod p) S :=
  let y := h₁ * x * h₁⁻¹
  let z := x * y * x⁻¹ * y⁻¹
  MonoidAlgebra.single (1 : S) (1 : ZMod p)
    - MonoidAlgebra.single (x * y * x⁻¹) (1 : ZMod p)
    + (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
      MonoidAlgebra.single h₁ (1 : ZMod p)
    - MonoidAlgebra.single h₂ (1 : ZMod p)

private noncomputable def jacW1 (S : Type) [Group S] (p : ℕ) (x h₁ : S) :
    MonoidAlgebra (ZMod p) S :=
  let y := h₁ * x * h₁⁻¹
  let z := x * y * x⁻¹ * y⁻¹
  (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
    (MonoidAlgebra.single (1 : S) (1 : ZMod p) - MonoidAlgebra.single y (1 : ZMod p))

private noncomputable def jacW2 (S : Type) [Group S] (p : ℕ) (x h₁ : S) :
    MonoidAlgebra (ZMod p) S :=
  let y := h₁ * x * h₁⁻¹
  let z := x * y * x⁻¹ * y⁻¹
  MonoidAlgebra.single (1 : S) (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)

/-! Part 1: Single-layer lifting through an elementary abelian p-kernel -/

private lemma zmod_nsmul_eq_of_pow_p_eq_one {K : Type} [CommGroup K]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ k : K, k ^ p = 1) (m n : ℕ) (h : m % p = n % p) (k : K) :
    k ^ m = k ^ n := by
  have hmod : ∀ t : ℕ, k ^ t = k ^ (t % p) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t p]
    rw [pow_add, pow_mul, hexp, one_pow, one_mul]
  rw [hmod m, hmod n, h]

private lemma single_mapDomain_jacV0 {E Q : Type} [Group E] [Group Q]
    (π : E →* Q) (p : ℕ) (x h₁ h₂ : E) :
    MonoidAlgebra.mapDomainRingHom (ZMod p) π (jacV0 E p x h₁ h₂) =
      jacV0 Q p (π x) (π h₁) (π h₂) := by
  simp only [jacV0, map_sub, map_add, map_mul, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, map_one, map_inv]

private lemma single_mapDomain_jacW1 {E Q : Type} [Group E] [Group Q]
    (π : E →* Q) (p : ℕ) (x h₁ : E) :
    MonoidAlgebra.mapDomainRingHom (ZMod p) π (jacW1 E p x h₁) =
      jacW1 Q p (π x) (π h₁) := by
  simp only [jacW1, map_sub, map_add, map_mul, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, map_one, map_inv]

private lemma single_mapDomain_jacW2 {E Q : Type} [Group E] [Group Q]
    (π : E →* Q) (p : ℕ) (x h₁ : E) :
    MonoidAlgebra.mapDomainRingHom (ZMod p) π (jacW2 E p x h₁) =
      jacW2 Q p (π x) (π h₁) := by
  simp only [jacW2, map_sub, map_add, map_mul, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, map_one, map_inv]

private lemma lift_abelian_p {E Q : Type} [Group E] [Group Q]
    (π : E →* Q) (hsurj : Function.Surjective π)
    (p : ℕ) (hp : p.Prime)
    (hcomm : ∀ a b : π.ker, a * b = b * a)
    (hexp : ∀ a : π.ker, a ^ p = 1)
    (x h₁ h₂ : Q)
    (hrel : x * (h₁ * x * h₁⁻¹) * x⁻¹ * (h₁ * x * h₁⁻¹)⁻¹ = h₂ * x * h₂⁻¹)
    (α β γ : MonoidAlgebra (ZMod p) Q)
    (hunit : jacV0 Q p x h₁ h₂ * α + jacW1 Q p x h₁ * β + jacW2 Q p x h₁ * γ = 1) :
    ∃ x' h₁' h₂' : E,
      π x' = x ∧ π h₁' = h₁ ∧ π h₂' = h₂ ∧
      x' * (h₁' * x' * h₁'⁻¹) * x'⁻¹ * (h₁' * x' * h₁'⁻¹)⁻¹ = h₂' * x' * h₂'⁻¹ := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  -- Equip K = π.ker with a CommGroup structure
  letI : CommGroup π.ker := { (inferInstance : Group π.ker) with mul_comm := hcomm }
  -- Equip Additive π.ker with a ZMod p - Module structure via ZMod.val
  letI : Module (ZMod p) (Additive π.ker) :=
    { smul := fun r a => Additive.ofMul ((Additive.toMul a) ^ r.val)
      one_smul := fun a => by
        change Additive.ofMul ((Additive.toMul a) ^ (1 : ZMod p).val) = a
        rw [ZMod.val_one, pow_one]
        rfl
      mul_smul := fun r s a => by
        change Additive.ofMul ((Additive.toMul a) ^ (r * s).val) =
          Additive.ofMul (((Additive.toMul a) ^ s.val) ^ r.val)
        rw [← pow_mul, mul_comm s.val r.val]
        congr 1
        exact zmod_nsmul_eq_of_pow_p_eq_one hp hexp _ _ (by simp [ZMod.val_mul]) _
      smul_zero := fun r => by
        change Additive.ofMul ((1 : π.ker) ^ r.val) = Additive.ofMul 1
        rw [one_pow]
      smul_add := fun r a b => by
        change Additive.ofMul ((Additive.toMul a * Additive.toMul b) ^ r.val) =
          Additive.ofMul ((Additive.toMul a) ^ r.val * (Additive.toMul b) ^ r.val)
        rw [mul_pow]
      add_smul := fun r s a => by
        change Additive.ofMul ((Additive.toMul a) ^ (r + s).val) =
          Additive.ofMul ((Additive.toMul a) ^ r.val * (Additive.toMul a) ^ s.val)
        rw [← pow_add]
        congr 1
        exact zmod_nsmul_eq_of_pow_p_eq_one hp hexp _ _ (by simp [ZMod.val_add]) _
      zero_smul := fun a => by
        change Additive.ofMul ((Additive.toMul a) ^ (0 : ZMod p).val) = Additive.ofMul 1
        rw [ZMod.val_zero, pow_zero] }
  -- Conjugation action of Q on π.ker (independent of lift in E because π.ker is abelian)
  have hconj_indep : ∀ g₁ g₂ : E, π g₁ = π g₂ → ∀ k : π.ker,
      g₁ * k.1 * g₁⁻¹ = g₂ * k.1 * g₂⁻¹ := by
    intro g₁ g₂ hpi k
    have hmem : g₁⁻¹ * g₂ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hpi, inv_mul_cancel]
    have hc : (⟨g₁⁻¹ * g₂, hmem⟩ : π.ker) * k = k * ⟨g₁⁻¹ * g₂, hmem⟩ := hcomm _ _
    have hcval : (g₁⁻¹ * g₂) * k.1 = k.1 * (g₁⁻¹ * g₂) := congrArg Subtype.val hc
    calc g₁ * k.1 * g₁⁻¹
        = g₁ * (k.1 * (g₁⁻¹ * g₂)) * g₂⁻¹ := by group
      _ = g₁ * ((g₁⁻¹ * g₂) * k.1) * g₂⁻¹ := by rw [hcval]
      _ = g₂ * k.1 * g₂⁻¹ := by group
  let conjE (g : E) (k : π.ker) : π.ker :=
    ⟨g * k.1 * g⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, mul_inv_cancel]⟩
  let conjQ (q : Q) (k : π.ker) : π.ker := conjE (hsurj q).choose k
  have hconjQ_eq : ∀ (g : E) (k : π.ker), conjQ (π g) k = conjE g k := by
    intro g k
    ext
    exact hconj_indep (hsurj (π g)).choose g (hsurj (π g)).choose_spec k
  have hconjQ_one : ∀ k : π.ker, conjQ 1 k = k := by
    intro k
    have := hconjQ_eq 1 k
    rw [map_one] at this
    rw [this]
    ext
    simp [conjE]
  have hconjQ_mul : ∀ q₁ q₂ : Q, ∀ k : π.ker, conjQ (q₁ * q₂) k = conjQ q₁ (conjQ q₂ k) := by
    intro q₁ q₂ k
    obtain ⟨g₁, rfl⟩ := hsurj q₁
    obtain ⟨g₂, rfl⟩ := hsurj q₂
    rw [← map_mul, hconjQ_eq, hconjQ_eq, hconjQ_eq]
    ext
    simp [conjE, mul_assoc]
  have hconjQ_k_mul : ∀ q : Q, ∀ k₁ k₂ : π.ker, conjQ q (k₁ * k₂) = conjQ q k₁ * conjQ q k₂ := by
    intro q k₁ k₂
    ext
    simp [conjQ, conjE, mul_assoc]
  let conjLin (q : Q) : Module.End (ZMod p) (Additive π.ker) :=
    { toFun := fun a => Additive.ofMul (conjQ q (Additive.toMul a))
      map_add' := fun a b => by
        change Additive.ofMul (conjQ q (Additive.toMul a * Additive.toMul b)) =
          Additive.ofMul (conjQ q (Additive.toMul a) * conjQ q (Additive.toMul b))
        rw [hconjQ_k_mul]
      map_smul' := fun r a => by
        change Additive.ofMul (conjQ q ((Additive.toMul a) ^ r.val)) =
          Additive.ofMul ((conjQ q (Additive.toMul a)) ^ r.val)
        congr 1
        induction r.val with
        | zero => simp [conjQ, conjE]
        | succ n ih => rw [pow_succ, hconjQ_k_mul, ih, pow_succ] }
  let conjMonHom : Q →* Module.End (ZMod p) (Additive π.ker) :=
    { toFun := conjLin
      map_one' := LinearMap.ext fun a => by
        change Additive.ofMul (conjQ 1 (Additive.toMul a)) = a
        rw [hconjQ_one]; rfl
      map_mul' := fun q₁ q₂ => LinearMap.ext fun a => by
        change Additive.ofMul (conjQ (q₁ * q₂) (Additive.toMul a)) =
          Additive.ofMul (conjQ q₁ (conjQ q₂ (Additive.toMul a)))
        rw [hconjQ_mul] }
  let actHom : MonoidAlgebra (ZMod p) Q →+* Module.End (ZMod p) (Additive π.ker) :=
    (MonoidAlgebra.lift (ZMod p) (Module.End (ZMod p) (Additive π.ker)) Q conjMonHom).toRingHom
  have hact_single : ∀ (q : Q) (k : π.ker),
      Additive.toMul (actHom (MonoidAlgebra.single q (1 : ZMod p)) (Additive.ofMul k)) =
        conjQ q k := by
    intro q k
    have h1 : actHom (MonoidAlgebra.single q (1 : ZMod p)) = conjMonHom q := by
      change MonoidAlgebra.lift (ZMod p) _ Q conjMonHom (MonoidAlgebra.of (ZMod p) Q q) = conjMonHom q
      exact MonoidAlgebra.lift_of conjMonHom q
    rw [h1]
    rfl
  -- Helper: push k ∈ π.ker past g ∈ E
  have hpush : ∀ (g : E) (k : π.ker), g * k.1 = (conjQ (π g) k).1 * g := by
    intro g k
    rw [hconjQ_eq]
    change g * k.1 = (g * k.1 * g⁻¹) * g
    group
  have hpush_inv : ∀ (g : E) (k : π.ker), g * k.1⁻¹ = ((conjQ (π g) k)⁻¹).1 * g := by
    intro g k
    have := hpush g k⁻¹
    rw [show conjQ (π g) k⁻¹ = (conjQ (π g) k)⁻¹ from by
      apply mul_left_cancel (a := conjQ (π g) k)
      rw [← hconjQ_k_mul, mul_inv_cancel, mul_inv_cancel]
      ext; simp [conjQ, conjE]] at this
    exact this
  -- Pick arbitrary lifts x₀, h₁₀, h₂₀ of x, h₁, h₂
  obtain ⟨x₀, hx₀⟩ := hsurj x
  obtain ⟨h₁₀, hh₁₀⟩ := hsurj h₁
  obtain ⟨h₂₀, hh₂₀⟩ := hsurj h₂
  let y₀ := h₁₀ * x₀ * h₁₀⁻¹
  let z₀ := x₀ * y₀ * x₀⁻¹ * y₀⁻¹
  let t₀ := h₂₀ * x₀ * h₂₀⁻¹
  let y := h₁ * x * h₁⁻¹
  let z := x * y * x⁻¹ * y⁻¹
  have hy₀ : π y₀ = y := by simp [y₀, y, hx₀, hh₁₀]
  have hz₀ : π z₀ = z := by simp [z₀, z, hx₀, hy₀]
  have ht₀ : π t₀ = z := by simp [t₀, z, y, hx₀, hh₂₀, ← hrel]
  have hb_mem : t₀ * z₀⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ht₀, hz₀, mul_inv_cancel]
  let b : π.ker := ⟨t₀ * z₀⁻¹, hb_mem⟩
  let v₀ : π.ker := Additive.toMul (actHom α (Additive.ofMul b))
  let w₁ : π.ker := Additive.toMul (actHom β (Additive.ofMul b))
  let w₂ : π.ker := (Additive.toMul (actHom γ (Additive.ofMul b)))⁻¹
  let x' := v₀.1 * x₀
  let h₁' := w₁.1 * h₁₀
  let h₂' := w₂.1 * h₂₀
  refine ⟨x', h₁', h₂', ?_, ?_, ?_, ?_⟩
  · simp [x', hx₀, MonoidHom.mem_ker.mp v₀.2]
  · simp [h₁', hh₁₀, MonoidHom.mem_ker.mp w₁.2]
  · simp [h₂', hh₂₀, MonoidHom.mem_ker.mp w₂.2]
  · -- Compute y' = h₁' * x' * h₁'⁻¹ = u_y.1 * y₀
    let u_y : π.ker := conjQ h₁ v₀ * w₁ * (conjQ y w₁)⁻¹
    have hy' : h₁' * x' * h₁'⁻¹ = u_y.1 * y₀ := by
      have h1 : h₁₀ * v₀.1 = (conjQ h₁ v₀).1 * h₁₀ := by rw [← hh₁₀]; exact hpush h₁₀ v₀
      have h2 : y₀ * w₁.1⁻¹ = ((conjQ y w₁)⁻¹).1 * y₀ := by rw [← hy₀]; exact hpush_inv y₀ w₁
      have hcomm1 : w₁.1 * (conjQ h₁ v₀).1 = (conjQ h₁ v₀).1 * w₁.1 :=
        congrArg Subtype.val (hcomm w₁ (conjQ h₁ v₀))
      calc h₁' * x' * h₁'⁻¹
          = w₁.1 * (h₁₀ * v₀.1) * x₀ * h₁₀⁻¹ * w₁.1⁻¹ := by simp [h₁', x', mul_assoc]
        _ = (w₁.1 * (conjQ h₁ v₀).1) * (h₁₀ * x₀ * h₁₀⁻¹) * w₁.1⁻¹ := by rw [h1]; group
        _ = ((conjQ h₁ v₀).1 * w₁.1) * (y₀ * w₁.1⁻¹) := by rw [hcomm1]; simp [y₀, mul_assoc]
        _ = ((conjQ h₁ v₀).1 * w₁.1) * (((conjQ y w₁)⁻¹).1 * y₀) := by rw [h2]
        _ = u_y.1 * y₀ := by simp [u_y, mul_assoc]
    -- Compute z' = x' * y' * x'⁻¹ * y'⁻¹ = u_z.1 * z₀
    let u_z : π.ker := v₀ * conjQ x u_y * (conjQ (x * y * x⁻¹) v₀)⁻¹ * (conjQ z u_y)⁻¹
    have hz' : x' * (h₁' * x' * h₁'⁻¹) * x'⁻¹ * (h₁' * x' * h₁'⁻¹)⁻¹ = u_z.1 * z₀ := by
      rw [hy']
      have h1 : x₀ * u_y.1 = (conjQ x u_y).1 * x₀ := by rw [← hx₀]; exact hpush x₀ u_y
      have h2 : (x₀ * y₀ * x₀⁻¹) * v₀.1⁻¹ = ((conjQ (x * y * x⁻¹) v₀)⁻¹).1 * (x₀ * y₀ * x₀⁻¹) := by
        have hpi : π (x₀ * y₀ * x₀⁻¹) = x * y * x⁻¹ := by simp [hx₀, hy₀]
        rw [← hpi]; exact hpush_inv _ v₀
      have h3 : z₀ * u_y.1⁻¹ = ((conjQ z u_y)⁻¹).1 * z₀ := by rw [← hz₀]; exact hpush_inv z₀ u_y
      calc (v₀.1 * x₀) * (u_y.1 * y₀) * (v₀.1 * x₀)⁻¹ * (u_y.1 * y₀)⁻¹
          = v₀.1 * (x₀ * u_y.1) * y₀ * x₀⁻¹ * v₀.1⁻¹ * y₀⁻¹ * u_y.1⁻¹ := by group
        _ = (v₀.1 * (conjQ x u_y).1) * ((x₀ * y₀ * x₀⁻¹) * v₀.1⁻¹) * y₀⁻¹ * u_y.1⁻¹ := by
              rw [h1]; group
        _ = (v₀.1 * (conjQ x u_y).1 * ((conjQ (x * y * x⁻¹) v₀)⁻¹).1) * (z₀ * u_y.1⁻¹) := by
              rw [h2]; simp [z₀, mul_assoc]
        _ = (v₀.1 * (conjQ x u_y).1 * ((conjQ (x * y * x⁻¹) v₀)⁻¹).1) * (((conjQ z u_y)⁻¹).1 * z₀) := by
              rw [h3]
        _ = u_z.1 * z₀ := by simp [u_z, mul_assoc]
    -- Compute t' = h₂' * x' * h₂'⁻¹ = u_t.1 * t₀ = (u_t * b).1 * z₀
    let u_t : π.ker := conjQ h₂ v₀ * w₂ * (conjQ z w₂)⁻¹
    have ht' : h₂' * x' * h₂'⁻¹ = (u_t * b).1 * z₀ := by
      have h1 : h₂₀ * v₀.1 = (conjQ h₂ v₀).1 * h₂₀ := by rw [← hh₂₀]; exact hpush h₂₀ v₀
      have h2 : t₀ * w₂.1⁻¹ = ((conjQ z w₂)⁻¹).1 * t₀ := by rw [← ht₀]; exact hpush_inv t₀ w₂
      have hcomm1 : w₂.1 * (conjQ h₂ v₀).1 = (conjQ h₂ v₀).1 * w₂.1 :=
        congrArg Subtype.val (hcomm w₂ (conjQ h₂ v₀))
      calc h₂' * x' * h₂'⁻¹
          = w₂.1 * (h₂₀ * v₀.1) * x₀ * h₂₀⁻¹ * w₂.1⁻¹ := by simp [h₂', x', mul_assoc]
        _ = (w₂.1 * (conjQ h₂ v₀).1) * (h₂₀ * x₀ * h₂₀⁻¹) * w₂.1⁻¹ := by rw [h1]; group
        _ = ((conjQ h₂ v₀).1 * w₂.1) * (t₀ * w₂.1⁻¹) := by rw [hcomm1]; simp [t₀, mul_assoc]
        _ = ((conjQ h₂ v₀).1 * w₂.1) * (((conjQ z w₂)⁻¹).1 * t₀) := by rw [h2]
        _ = u_t.1 * (b.1 * z₀) := by simp [u_t, b, mul_assoc]
        _ = (u_t * b).1 * z₀ := by simp [mul_assoc]
    rw [hz', ht']
    suffices hu : u_z = u_t * b by rw [hu]
    -- Translate u_z * u_t⁻¹ = b into Additive π.ker and apply hunit!
    suffices hadd : Additive.ofMul u_z - Additive.ofMul u_t = Additive.ofMul b by
      have h2 : u_z * u_t⁻¹ = b := by
        apply Additive.ofMul.injective
        rw [ofMul_mul, ofMul_inv, ← sub_eq_add_neg]
        exact hadd
      calc u_z = (u_z * u_t⁻¹) * u_t := by group
        _ = b * u_t := by rw [h2]
        _ = u_t * b := hcomm b u_t
    -- Express Additive.ofMul u_z - Additive.ofMul u_t using actHom!
    have hact_b : actHom (jacV0 Q p x h₁ h₂ * α + jacW1 Q p x h₁ * β + jacW2 Q p x h₁ * γ)
        (Additive.ofMul b) = Additive.ofMul b := by
      rw [hunit, map_one]; rfl
    rw [← hact_b]
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply]
    have hv0_eq : actHom α (Additive.ofMul b) = Additive.ofMul v₀ := rfl
    have hw1_eq : actHom β (Additive.ofMul b) = Additive.ofMul w₁ := rfl
    have hw2_eq : actHom γ (Additive.ofMul b) = Additive.ofMul w₂⁻¹ := by
      change actHom γ (Additive.ofMul b) = Additive.ofMul ((Additive.toMul (actHom γ (Additive.ofMul b)))⁻¹)⁻¹
      rw [inv_inv]; rfl
    rw [hv0_eq, hw1_eq, hw2_eq]
    -- Expand jacV0, jacW1, jacW2 using hact_single
    have hs : ∀ (q : Q) (k : π.ker),
        actHom (MonoidAlgebra.single q (1 : ZMod p)) (Additive.ofMul k) =
          Additive.ofMul (conjQ q k) := fun q k => by
      exact congrArg Additive.ofMul (hact_single q k)
    have h1_act : ∀ k : π.ker,
        actHom (MonoidAlgebra.single (1 : Q) (1 : ZMod p)) (Additive.ofMul k) =
          Additive.ofMul k := fun k => by rw [hs, hconjQ_one]
    have h_uy_add : Additive.ofMul u_y =
        Additive.ofMul (conjQ h₁ v₀) + Additive.ofMul w₁ - Additive.ofMul (conjQ y w₁) := by
      simp [u_y, sub_eq_add_neg, ofMul_mul, ofMul_inv]
    have h_uz_add : Additive.ofMul u_z =
        Additive.ofMul v₀ + Additive.ofMul (conjQ x u_y)
        - Additive.ofMul (conjQ (x * y * x⁻¹) v₀) - Additive.ofMul (conjQ z u_y) := by
      simp [u_z, sub_eq_add_neg, ofMul_mul, ofMul_inv]
    have h_ut_add : Additive.ofMul u_t =
        Additive.ofMul (conjQ h₂ v₀) + Additive.ofMul w₂ - Additive.ofMul (conjQ z w₂) := by
      simp [u_t, sub_eq_add_neg, ofMul_mul, ofMul_inv]
    have h_cx_uy : Additive.ofMul (conjQ x u_y) =
        Additive.ofMul (conjQ (x * h₁) v₀) + Additive.ofMul (conjQ x w₁)
        - Additive.ofMul (conjQ (x * y) w₁) := by
      rw [← hs x u_y, h_uy_add, map_sub, map_add, hs, hs, hs, ← hconjQ_mul, ← hconjQ_mul]
    have h_cz_uy : Additive.ofMul (conjQ z u_y) =
        Additive.ofMul (conjQ (z * h₁) v₀) + Additive.ofMul (conjQ z w₁)
        - Additive.ofMul (conjQ (z * y) w₁) := by
      rw [← hs z u_y, h_uy_add, map_sub, map_add, hs, hs, hs, ← hconjQ_mul, ← hconjQ_mul]
    have h_w2inv : Additive.ofMul w₂⁻¹ = - Additive.ofMul w₂ := ofMul_inv w₂
    rw [h_uz_add, h_ut_add, h_cx_uy, h_cz_uy, h_w2inv]
    simp only [jacV0, jacW1, jacW2, y, z, map_sub, map_add, map_mul, LinearMap.sub_apply,
      LinearMap.add_apply, Module.End.mul_apply, map_neg, h1_act, hs, ← hconjQ_mul]
    abel

/-! Part 2: Nilpotency of the kernel of `mapDomainRingHom` for p-groups -/

private lemma aug_nilpotent_of_isPGroup {P : Type} [Group P] [Finite P]
    (p : ℕ) (hp : p.Prime) (hP : IsPGroup p P) :
    ∃ N : ℕ, ∀ L : List (MonoidAlgebra (ZMod p) P),
      L.length = N →
      (∀ a ∈ L, MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : P →* Unit) a = 0) →
      L.prod = 0 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- Strong induction on Nat.card P
  suffices h : ∀ m : ℕ, ∀ (P : Type) [Group P] [Finite P],
      IsPGroup p P → Nat.card P = m →
      ∃ N : ℕ, ∀ L : List (MonoidAlgebra (ZMod p) P),
        L.length = N →
        (∀ a ∈ L, MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : P →* Unit) a = 0) →
        L.prod = 0 from h (Nat.card P) P hP rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P _ _ hP hcard
    by_cases htriv : Nat.card P ≤ 1
    · refine ⟨1, fun L hlen hmem => ?_⟩
      cases L with
      | nil => simp at hlen
      | cons a tl =>
        simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen
        subst hlen
        simp only [List.prod_cons, List.prod_nil, mul_one]
        have ha := hmem a (by simp)
        haveI : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp htriv
        have hzero : ∀ u : MonoidAlgebra (ZMod p) P,
            MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : P →* Unit) u = 0 → u = 0 := by
          intro u hu
          have hu1 : u = MonoidAlgebra.single (1 : P) (u.coeff 1) := by
            clear hu
            induction u using MonoidAlgebra.induction_linear with
            | zero => simp
            | add x y hx hy =>
              rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_add]
              exact congrArg₂ (· + ·) hx hy
            | single m r =>
              rw [Subsingleton.elim m 1]
              simp [MonoidAlgebra.coeff_single]
          rw [hu1] at hu ⊢
          rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single] at hu
          have hc : u.coeff 1 = 0 := by
            have := congrArg (fun f : MonoidAlgebra (ZMod p) Unit => f.coeff ()) hu
            simpa [MonoidAlgebra.coeff_single] using this
          rw [hc, MonoidAlgebra.single_zero]
        exact hzero a ha
    · push_neg at htriv
      haveI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp htriv
      have hZnt : Nontrivial (Subgroup.center P) := hP.center_nontrivial
      have hZcard : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
      have hZp : IsPGroup p (Subgroup.center P) := hP.to_subgroup (Subgroup.center P)
      have hpdvdZ : p ∣ Nat.card (Subgroup.center P) := by
        obtain ⟨k, hk⟩ := (IsPGroup.iff_card (G := Subgroup.center P)).mp hZp
        cases k with
        | zero => rw [hk, pow_zero] at hZcard; omega
        | succ k => rw [hk, pow_succ]; exact dvd_mul_left p _
      haveI : Fintype (Subgroup.center P) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hpdvdZ
      obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card p hpdvdZ
      let C : Subgroup P := Subgroup.zpowers c.1
      have hC_le_Z : C ≤ Subgroup.center P := by
        rw [Subgroup.zpowers_le]
        exact c.2
      haveI hC_norm : C.Normal := by
        constructor
        intro a ha g
        have haZ : a ∈ Subgroup.center P := hC_le_Z ha
        rw [Subgroup.mem_center_iff] at haZ
        rw [haZ g, mul_inv_cancel_right]
        exact ha
      have hc_pow : c.1 ^ p = 1 := by
        have : c ^ p = 1 := by rw [← hc_ord]; exact pow_orderOf_eq_one c
        exact congrArg Subtype.val this
      have hC_card : Nat.card C = p := by
        rw [Nat.card_zpowers]
        have : orderOf c.1 = orderOf c := Subgroup.orderOf_coe c
        rw [this, hc_ord]
      have hQ_lt : Nat.card (P ⧸ C) < m := by
        rw [← hcard]
        have hmul : Nat.card C * Nat.card (P ⧸ C) = Nat.card P := by
          rw [← Subgroup.index_eq_card, Subgroup.card_mul_index C]
        have hpos : 0 < Nat.card (P ⧸ C) := Nat.card_pos
        have hp2 : 1 < p := hp.one_lt
        rw [hC_card] at hmul
        nlinarith
      have hQp : IsPGroup p (P ⧸ C) := hP.to_quotient C
      obtain ⟨N₀, hN₀⟩ := ih (Nat.card (P ⧸ C)) hQ_lt (P ⧸ C) hQp rfl
      -- Let d = 1 - single c.1 1 ∈ (ZMod p)[P]. It is CENTRAL and d ^ p = 0!
      let d : MonoidAlgebra (ZMod p) P :=
        1 - MonoidAlgebra.single c.1 (1 : ZMod p)
      have hd_comm : ∀ r : MonoidAlgebra (ZMod p) P, r * d = d * r := by
        intro r
        have hc_comm : ∀ x : P, x * c.1 = c.1 * x := fun x => (Subgroup.mem_center_iff.mp c.2 x)
        have hsc : ∀ x : P, MonoidAlgebra.single x (1 : ZMod p) * MonoidAlgebra.single c.1 1 =
            MonoidAlgebra.single c.1 1 * MonoidAlgebra.single x 1 := fun x => by
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hc_comm]
        -- Show single c.1 1 commutes with r by Finsupp.induction
        have hcr : r * MonoidAlgebra.single c.1 (1 : ZMod p) =
            MonoidAlgebra.single c.1 (1 : ZMod p) * r := by
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => rw [add_mul, mul_add, ha, hb]
          | single x s =>
            rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hc_comm,
              mul_one, one_mul]
        dsimp [d]
        rw [mul_sub, sub_mul, mul_one, one_mul, hcr]
      have hd_pow : d ^ p = 0 := by
        haveI hchar : CharP (MonoidAlgebra (ZMod p) P) p := by
          rw [charP_iff]
          intro n
          have hcast : (n : MonoidAlgebra (ZMod p) P) = MonoidAlgebra.single (1 : P) (n : ZMod p) := by
            induction n with
            | zero => simp
            | succ k ih =>
              rw [Nat.cast_succ, Nat.cast_succ, ih, MonoidAlgebra.one_def, ← MonoidAlgebra.single_add]
          rw [hcast]
          constructor
          · intro h0
            have hc0 : (n : ZMod p) = 0 := by
              have := congrArg (fun f : MonoidAlgebra (ZMod p) P => f.coeff 1) h0
              simpa [MonoidAlgebra.coeff_single] using this
            exact (ZMod.natCast_eq_zero_iff n p).mp hc0
          · intro hdvd
            rw [(ZMod.natCast_eq_zero_iff n p).mpr hdvd, MonoidAlgebra.single_zero]
        have hcomm1 : Commute (1 : MonoidAlgebra (ZMod p) P)
            (- MonoidAlgebra.single c.1 (1 : ZMod p)) := Commute.one_left _
        have hsub : d = 1 + (- MonoidAlgebra.single c.1 (1 : ZMod p)) := sub_eq_add_neg _ _
        rw [hsub]
        have hfrob : (1 + (- MonoidAlgebra.single c.1 (1 : ZMod p))) ^ p =
            (1 : MonoidAlgebra (ZMod p) P) ^ p + (- MonoidAlgebra.single c.1 (1 : ZMod p)) ^ p := by
          rw [hcomm1.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
            Nat.sub_self, pow_zero, mul_one]
          rw [Finset.sum_eq_single 0]
          · simp [add_comm]
          · intro k hk hkne
            rw [Finset.mem_range] at hk
            have hdvd : p ∣ p.choose k := hp.dvd_choose_self hkne hk
            have h0 : ((p.choose k : ℕ) : MonoidAlgebra (ZMod p) P) = 0 :=
              (CharP.cast_eq_zero_iff (MonoidAlgebra (ZMod p) P) p _).mpr hdvd
            rw [h0, mul_zero]
          · intro h0; exact absurd (Finset.mem_range.mpr hp.pos) h0
        rw [hfrob, one_pow]
        have hcp : (MonoidAlgebra.single c.1 (1 : ZMod p)) ^ p = 1 := by
          have : ∀ k : ℕ, (MonoidAlgebra.single c.1 (1 : ZMod p)) ^ k =
              MonoidAlgebra.single (c.1 ^ k) (1 : ZMod p) := by
            intro k
            induction k with
            | zero => simp [MonoidAlgebra.one_def]
            | succ k ih => rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, pow_succ]
          rw [this p, hc_pow, MonoidAlgebra.one_def]
        by_cases hp2 : p = 2
        · subst hp2
          rw [neg_sq, hcp, one_add_one_eq_two]
          exact CharP.cast_eq_zero (MonoidAlgebra (ZMod 2) P) 2
        · have hodd : Odd p := hp.odd_of_ne_two hp2
          rw [hodd.neg_pow, hcp, add_neg_cancel]
      -- Every element in ker(mapDomain (mk' C)) is a multiple of d!
      have hker_dvd : ∀ r : MonoidAlgebra (ZMod p) P,
          MonoidAlgebra.mapDomainRingHom (ZMod p) (QuotientGroup.mk' C) r = 0 →
          ∃ s : MonoidAlgebra (ZMod p) P, r = d * s := by
        intro r hr
        -- For every x ∈ P, write r as ∑_{q : P ⧸ C} ∑_{x ∈ coset q} r(x) * single x 1
        -- Pick transversal t : P ⧸ C → P
        let t : P ⧸ C → P := fun q => (QuotientGroup.mk'_surjective C q).choose
        have ht : ∀ q, QuotientGroup.mk' C (t q) = q :=
          fun q => (QuotientGroup.mk'_surjective C q).choose_spec
        -- For every x ∈ P, x * (t (mk' C x))⁻¹ ∈ C = zpowers c.1, so ∃ k : ℕ, x = c.1^k * t(mk' C x)
        -- Hence single x 1 - single (t (mk' C x)) 1 = d * something!
        have hdiff : ∀ x : P, ∃ s : MonoidAlgebra (ZMod p) P,
            MonoidAlgebra.single x (1 : ZMod p) -
              MonoidAlgebra.single (t (QuotientGroup.mk' C x)) (1 : ZMod p) = d * s := by
          intro x
          have hmem : x * (t (QuotientGroup.mk' C x))⁻¹ ∈ C := by
            rw [← QuotientGroup.eq_one_iff]
            change QuotientGroup.mk' C (x * (t (QuotientGroup.mk' C x))⁻¹) = 1
            rw [map_mul, map_inv, ht, mul_inv_cancel]
          rcases hmem with ⟨k, hk⟩
          have hpow : c.1 ^ k = c.1 ^ (k % (p : ℤ)).toNat := by
            have hdiv : k = (p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ) := (Int.mul_ediv_add_emod k p).symm
            conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hc_pow, one_zpow, one_mul]
            have hnn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp.ne_zero)
            rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
          let n := (k % (p : ℤ)).toNat
          have hx : x = c.1 ^ n * t (QuotientGroup.mk' C x) := by
            have : c.1 ^ n = x * (t (QuotientGroup.mk' C x))⁻¹ := by
              rw [← hpow]; exact hk
            calc x = (x * (t (QuotientGroup.mk' C x))⁻¹) * t (QuotientGroup.mk' C x) := by group
              _ = c.1 ^ n * t (QuotientGroup.mk' C x) := by rw [← this]
          -- Prove by induction on n that single (c.1^n) 1 - 1 = d * u
          have hpow_diff : ∀ j : ℕ, ∃ u : MonoidAlgebra (ZMod p) P,
              MonoidAlgebra.single (c.1 ^ j) (1 : ZMod p) - 1 = d * u := by
            intro j
            induction j with
            | zero =>
              refine ⟨0, ?_⟩
              simp [MonoidAlgebra.one_def]
            | succ j ih =>
              obtain ⟨u, hu⟩ := ih
              refine ⟨u - MonoidAlgebra.single (c.1 ^ j) (1 : ZMod p), ?_⟩
              rw [mul_sub, ← hu]
              dsimp [d]
              rw [sub_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, pow_succ']
              abel
          obtain ⟨u, hu⟩ := hpow_diff n
          refine ⟨u * MonoidAlgebra.single (t (QuotientGroup.mk' C x)) (1 : ZMod p), ?_⟩
          rw [← mul_assoc, ← hu, sub_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, ← hx]
        -- By MonoidAlgebra.induction_linear, r - mapDomain t (mapDomain (mk' C) r) = d * s!
        have hrepr : ∀ a : MonoidAlgebra (ZMod p) P, ∃ s : MonoidAlgebra (ZMod p) P,
            a - MonoidAlgebra.mapDomain t (MonoidAlgebra.mapDomain (QuotientGroup.mk' C) a) = d * s := by
          intro a
          induction a using MonoidAlgebra.induction_linear with
          | zero =>
            refine ⟨0, ?_⟩
            simp [MonoidAlgebra.mapDomain_zero]
          | add a₁ a₂ ih₁ ih₂ =>
            obtain ⟨s₁, hs₁⟩ := ih₁
            obtain ⟨s₂, hs₂⟩ := ih₂
            refine ⟨s₁ + s₂, ?_⟩
            rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, mul_add, ← hs₁, ← hs₂]
            abel
          | single x coeff =>
            obtain ⟨s, hs⟩ := hdiff x
            refine ⟨MonoidAlgebra.single (1 : P) coeff * s, ?_⟩
            rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
            rw [← mul_assoc, ← hd_comm (MonoidAlgebra.single (1 : P) coeff), mul_assoc, ← hs,
              mul_sub]
            simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
        obtain ⟨s, hs⟩ := hrepr r
        have hhr : MonoidAlgebra.mapDomain (QuotientGroup.mk' C) r = 0 := hr
        rw [hhr, MonoidAlgebra.mapDomain_zero, sub_zero] at hs
        exact ⟨s, hs⟩
      -- Now N = p * N₀ works!
      refine ⟨p * N₀, fun L hlen hmem => ?_⟩
      -- Every block of length N₀ has product in ker(mapDomain (mk' C)), hence = d * s_i!
      have hblock : ∀ k : ℕ, ∀ M : List (MonoidAlgebra (ZMod p) P),
          M.length = k * N₀ →
          (∀ a ∈ M, MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : P →* Unit) a = 0) →
          ∃ s : MonoidAlgebra (ZMod p) P, M.prod = d ^ k * s := by
        intro k
        induction k with
        | zero =>
          intro M hM _
          simp only [zero_mul, List.length_eq_zero_iff] at hM
          subst hM
          exact ⟨1, by simp⟩
        | succ k ihk =>
          intro M hM hMmem
          let M₁ := M.take N₀
          let M₂ := M.drop N₀
          have hMsplit : M = M₁ ++ M₂ := (List.take_append_drop N₀ M).symm
          have hM1len : M₁.length = N₀ := by
            rw [List.length_take, hM, Nat.succ_mul]
            exact min_eq_left (Nat.le_add_left N₀ (k * N₀))
          have hM2len : M₂.length = k * N₀ := by
            rw [List.length_drop, hM, Nat.succ_mul]
            omega
          have hM1ker : MonoidAlgebra.mapDomainRingHom (ZMod p) (QuotientGroup.mk' C) M₁.prod = 0 := by
            rw [map_list_prod]
            apply hN₀ (M₁.map (MonoidAlgebra.mapDomainRingHom (ZMod p) (QuotientGroup.mk' C)))
            · rw [List.length_map, hM1len]
            · intro b hb
              rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
              have haM : a ∈ M := hMsplit ▸ List.mem_append_left M₂ ha
              have hcomp : (MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : (P ⧸ C) →* Unit)).comp
                  (MonoidAlgebra.mapDomainRingHom (ZMod p) (QuotientGroup.mk' C)) =
                  MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : P →* Unit) := by
                rw [← MonoidAlgebra.mapDomainRingHom_comp]
                rfl
              exact (RingHom.congr_fun hcomp a).trans (hMmem a haM)
          obtain ⟨s₁, hs₁⟩ := hker_dvd M₁.prod hM1ker
          obtain ⟨s₂, hs₂⟩ := ihk M₂ hM2len (fun a ha => hMmem a (hMsplit ▸ List.mem_append_right M₁ ha))
          refine ⟨s₁ * s₂, ?_⟩
          rw [hMsplit, List.prod_append, hs₁, hs₂, pow_succ']
          have hcomm_d : ∀ j : ℕ, s₁ * d ^ j = d ^ j * s₁ := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj => rw [pow_succ, ← mul_assoc, ihj, mul_assoc, hd_comm, ← mul_assoc]
          calc d * s₁ * (d ^ k * s₂)
              = d * (s₁ * d ^ k) * s₂ := by noncomm_ring
            _ = d * (d ^ k * s₁) * s₂ := by rw [hcomm_d k]
            _ = d * d ^ k * (s₁ * s₂) := by noncomm_ring
      obtain ⟨s, hs⟩ := hblock p L hlen hmem
      rw [hs, hd_pow, zero_mul]

private lemma ker_mapDomain_nilpotent_of_isPGroup {E S : Type} [Group E] [Group S] [Finite E]
    (π : E →* S) (p : ℕ) (hp : p.Prime) (hP : IsPGroup p π.ker) :
    ∀ z : MonoidAlgebra (ZMod p) E,
      MonoidAlgebra.mapDomainRingHom (ZMod p) π z = 0 → IsNilpotent z := by
  classical
  obtain ⟨N, hN⟩ := aug_nilpotent_of_isPGroup (P := π.ker) p hp hP
  let emb : MonoidAlgebra (ZMod p) π.ker →+* MonoidAlgebra (ZMod p) E :=
    MonoidAlgebra.mapDomainRingHom (ZMod p) π.ker.subtype
  let I : Set (MonoidAlgebra (ZMod p) E) :=
    {u | ∃ a : MonoidAlgebra (ZMod p) π.ker,
      MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : π.ker →* Unit) a = 0 ∧ emb a = u}
  -- Conjugation by e ∈ E preserves I!
  have hconj_I : ∀ (e : E) (u : MonoidAlgebra (ZMod p) E), u ∈ I →
      ∃ u' ∈ I, MonoidAlgebra.single e (1 : ZMod p) * u = u' * MonoidAlgebra.single e (1 : ZMod p) := by
    rintro e u ⟨a, ha0, rfl⟩
    let conjK : π.ker →* π.ker :=
      { toFun := fun k => ⟨e * k.1 * e⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, mul_inv_cancel]⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by
          ext; change e * (x.1 * y.1) * e⁻¹ = (e * x.1 * e⁻¹) * (e * y.1 * e⁻¹); group }
    let a' : MonoidAlgebra (ZMod p) π.ker := MonoidAlgebra.mapDomainRingHom (ZMod p) conjK a
    refine ⟨emb a', ⟨a', ?_, rfl⟩, ?_⟩
    · have hcomp : (MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : π.ker →* Unit)).comp
          (MonoidAlgebra.mapDomainRingHom (ZMod p) conjK) =
          MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : π.ker →* Unit) := by
        rw [← MonoidAlgebra.mapDomainRingHom_comp]; rfl
      exact (RingHom.congr_fun hcomp a).trans ha0
    · clear ha0
      change MonoidAlgebra.single e (1 : ZMod p) * emb a =
        emb (MonoidAlgebra.mapDomainRingHom (ZMod p) conjK a) * MonoidAlgebra.single e (1 : ZMod p)
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
      | single k r =>
        change MonoidAlgebra.single e (1 : ZMod p) *
            MonoidAlgebra.mapDomainRingHom (ZMod p) π.ker.subtype (MonoidAlgebra.single k r) =
          MonoidAlgebra.mapDomainRingHom (ZMod p) π.ker.subtype
            (MonoidAlgebra.mapDomainRingHom (ZMod p) conjK (MonoidAlgebra.single k r)) *
            MonoidAlgebra.single e (1 : ZMod p)
        simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        congr 1; change e * k.1 = (e * k.1 * e⁻¹) * e; group
  -- Every z ∈ ker(mapDomain π) is a finite sum of u_i * single e_i 1 with u_i ∈ I!
  have hker_decomp : ∀ z : MonoidAlgebra (ZMod p) E,
      MonoidAlgebra.mapDomainRingHom (ZMod p) π z = 0 →
      ∃ L : List (MonoidAlgebra (ZMod p) E × E),
        (∀ p_el ∈ L, p_el.1 ∈ I) ∧
        z = (L.map (fun p_el => p_el.1 * MonoidAlgebra.single p_el.2 (1 : ZMod p))).sum := by
    intro z hz
    let t : S → E := fun s => if h : ∃ e : E, π e = s then h.choose else 1
    have ht : ∀ e : E, π (t (π e)) = π e := fun e => by
      dsimp [t]; rw [dif_pos ⟨e, rfl⟩]; exact (⟨e, rfl⟩ : ∃ e' : E, π e' = π e).choose_spec
    have hrepr : ∀ a : MonoidAlgebra (ZMod p) E,
        ∃ L : List (MonoidAlgebra (ZMod p) E × E),
          (∀ p_el ∈ L, p_el.1 ∈ I) ∧
          a - MonoidAlgebra.mapDomain t (MonoidAlgebra.mapDomain π a) =
            (L.map (fun p_el => p_el.1 * MonoidAlgebra.single p_el.2 (1 : ZMod p))).sum := by
      intro a
      induction a using MonoidAlgebra.induction_linear with
      | zero =>
        refine ⟨[], by simp, ?_⟩
        simp [MonoidAlgebra.mapDomain_zero]
      | add a₁ a₂ ih₁ ih₂ =>
        obtain ⟨L₁, hL₁I, hL₁⟩ := ih₁
        obtain ⟨L₂, hL₂I, hL₂⟩ := ih₂
        refine ⟨L₁ ++ L₂, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hL₁I x h1
          · exact hL₂I x h2
        · rw [List.map_append, List.sum_append, ← hL₁, ← hL₂,
            MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add]
          abel
      | single e coeff =>
        let k_el : π.ker := ⟨e * (t (π e))⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, ht, mul_inv_cancel]⟩
        let u_el : MonoidAlgebra (ZMod p) π.ker :=
          MonoidAlgebra.single k_el coeff - MonoidAlgebra.single 1 coeff
        refine ⟨[(emb u_el, t (π e))], ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton.mp hx]
          refine ⟨u_el, ?_, rfl⟩
          simp [u_el, map_sub, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        · simp only [List.map_singleton, List.sum_singleton, MonoidAlgebra.mapDomain_single]
          simp only [emb, u_el, map_sub, MonoidAlgebra.mapDomainRingHom_apply,
            MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, OneMemClass.coe_one,
            sub_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul, k_el, inv_mul_cancel_right]
    obtain ⟨L, hLI, hL⟩ := hrepr z
    have hhz : MonoidAlgebra.mapDomain π z = 0 := hz
    rw [hhz, MonoidAlgebra.mapDomain_zero, sub_zero] at hL
    exact ⟨L, hLI, hL⟩
  have hlist_sum_mul : ∀ {R : Type} [Ring R] (L : List R) (a : R),
      L.sum * a = (L.map (· * a)).sum := by
    intro R _ L a
    induction L with
    | nil => simp
    | cons x tl ih => simp [add_mul, ih]
  have hlist_mul_sum : ∀ {R : Type} [Ring R] (a : R) (L : List R),
      a * L.sum = (L.map (a * ·)).sum := by
    intro R _ a L
    induction L with
    | nil => simp
    | cons x tl ih => simp [mul_add, ih]
  have hlist_sum_flatMap : ∀ {α R : Type} [AddCommMonoid R] (L : List α) (f : α → List R),
      (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
    intro α R _ L f
    induction L with
    | nil => simp
    | cons x tl ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hlist_map_attach : ∀ {α β : Type} (L : List α) (f : α → β),
      L.attach.map (fun x => f x.1) = L.map f := by
    intro α β L f
    induction L with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map]
      exact congrArg (f x :: ·) ih
  -- Product of k elements of the form sum(u * single e 1) is a sum of (u₁*...*u_k) * single e 1
  intro z hz
  obtain ⟨Lz, hLzI, hLz_eq⟩ := hker_decomp z hz
  refine ⟨N, ?_⟩
  -- Prove by induction on k that z^k is a sum of (emb (prod of k elems in I_P)) * single e 1
  have hpow : ∀ k : ℕ, ∃ M : List (List (MonoidAlgebra (ZMod p) π.ker) × E),
      (∀ entry ∈ M, entry.1.length = k ∧
        ∀ a ∈ entry.1, MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : π.ker →* Unit) a = 0) ∧
      z ^ k = (M.map (fun entry => emb entry.1.prod * MonoidAlgebra.single entry.2 (1 : ZMod p))).sum := by
    intro k
    induction k with
    | zero =>
      refine ⟨[([], 1)], ?_, ?_⟩
      · intro entry hentry
        rw [List.mem_singleton.mp hentry]
        simp
      · simp [MonoidAlgebra.one_def, emb]
    | succ k ih =>
      obtain ⟨M, hMprop, hMeq⟩ := ih
      -- z ^ (k + 1) = z ^ k * z
      -- For each (L₁, e₁) in M and (u₂, e₂) in Lz:
      --   emb L₁.prod * single e₁ 1 * u₂ * single e₂ 1
      --   = emb L₁.prod * u₂' * single (e₁ * e₂) 1 = emb (L₁ ++ [a₂']).prod * single (e₁ * e₂) 1
      have hstep : ∀ (entry : List (MonoidAlgebra (ZMod p) π.ker) × E),
          entry ∈ M →
          ∀ (p_el : MonoidAlgebra (ZMod p) E × E), p_el ∈ Lz →
          ∃ a' : MonoidAlgebra (ZMod p) π.ker,
            MonoidAlgebra.mapDomainRingHom (ZMod p) (1 : π.ker →* Unit) a' = 0 ∧
            (emb entry.1.prod * MonoidAlgebra.single entry.2 (1 : ZMod p)) *
              (p_el.1 * MonoidAlgebra.single p_el.2 (1 : ZMod p)) =
            emb (entry.1 ++ [a']).prod * MonoidAlgebra.single (entry.2 * p_el.2) (1 : ZMod p) := by
        intro entry _ p_el hp_el
        obtain ⟨u', ⟨a', ha'0, rfl⟩, hu'⟩ := hconj_I entry.2 p_el.1 (hLzI p_el hp_el)
        refine ⟨a', ha'0, ?_⟩
        rw [List.prod_append, List.prod_singleton, map_mul]
        calc (emb entry.1.prod * MonoidAlgebra.single entry.2 (1 : ZMod p)) *
              (p_el.1 * MonoidAlgebra.single p_el.2 (1 : ZMod p))
            = emb entry.1.prod * (MonoidAlgebra.single entry.2 (1 : ZMod p) * p_el.1) *
                MonoidAlgebra.single p_el.2 (1 : ZMod p) := by noncomm_ring
          _ = emb entry.1.prod * (emb a' * MonoidAlgebra.single entry.2 (1 : ZMod p)) *
                MonoidAlgebra.single p_el.2 (1 : ZMod p) := by rw [hu']
          _ = (emb entry.1.prod * emb a') *
                (MonoidAlgebra.single entry.2 (1 : ZMod p) * MonoidAlgebra.single p_el.2 (1 : ZMod p)) := by
                noncomm_ring
          _ = (emb entry.1.prod * emb a') * MonoidAlgebra.single (entry.2 * p_el.2) (1 : ZMod p) := by
                rw [MonoidAlgebra.single_mul_single, one_mul]
      -- Build the combined list using List.flatMap
      let pairs := M.attach.flatMap (fun ⟨entry, hme⟩ =>
        Lz.attach.map (fun ⟨p_el, hpe⟩ =>
          let a' := (hstep entry hme p_el hpe).choose
          (entry.1 ++ [a'], entry.2 * p_el.2)))
      refine ⟨pairs, ?_, ?_⟩
      · intro x hx
        rcases List.mem_flatMap.mp hx with ⟨⟨entry, hme⟩, _, hx2⟩
        rcases List.mem_map.mp hx2 with ⟨⟨p_el, hpe⟩, _, rfl⟩
        have hlen1 := (hMprop entry hme).1
        have hmem1 := (hMprop entry hme).2
        have ha'0 := (hstep entry hme p_el hpe).choose_spec.1
        refine ⟨by simp [hlen1], fun a ha => ?_⟩
        rcases List.mem_append.mp ha with h1 | h2
        · exact hmem1 a h1
        · rw [List.mem_singleton.mp h2]; exact ha'0
      · rw [pow_succ, hMeq, hLz_eq]
        rw [hlist_sum_mul]
        dsimp only [pairs]
        rw [List.map_flatMap, hlist_sum_flatMap, List.map_map]
        rw [← hlist_map_attach M]
        congr 1
        refine List.map_congr_left fun ⟨entry, hme⟩ _ => ?_
        dsimp only [Function.comp_apply]
        rw [hlist_mul_sum, ← hlist_map_attach Lz]
        simp only [List.map_map]
        congr 1
        refine List.map_congr_left fun ⟨p_el, hpe⟩ _ => ?_
        exact (hstep entry hme p_el hpe).choose_spec.2
  obtain ⟨M, hMprop, hMeq⟩ := hpow N
  rw [hMeq]
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨entry, hme, rfl⟩
  have hprod0 : entry.1.prod = 0 := hN entry.1 (hMprop entry hme).1 (hMprop entry hme).2
  rw [hprod0, map_zero, zero_mul]

private lemma lift_unit_ideal_of_isPGroup {E S : Type} [Group E] [Group S] [Finite E]
    (π : E →* S) (hsurj : Function.Surjective π)
    (p : ℕ) (hp : p.Prime) (hP : IsPGroup p π.ker)
    (x h₁ h₂ : E)
    (α β γ : MonoidAlgebra (ZMod p) S)
    (hunit : jacV0 S p (π x) (π h₁) (π h₂) * α + jacW1 S p (π x) (π h₁) * β +
      jacW2 S p (π x) (π h₁) * γ = 1) :
    ∃ α' β' γ' : MonoidAlgebra (ZMod p) E,
      jacV0 E p x h₁ h₂ * α' + jacW1 E p x h₁ * β' + jacW2 E p x h₁ * γ' = 1 := by
  classical
  have hmap_surj : Function.Surjective (MonoidAlgebra.mapDomainRingHom (ZMod p) π) := by
    intro a
    -- Pick a section t : S → E
    let t : S → E := fun s => (hsurj s).choose
    have ht : ∀ s, π (t s) = s := fun s => (hsurj s).choose_spec
    refine ⟨MonoidAlgebra.mapDomain t a, ?_⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, hx, hy]
    | single s r =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single, ht s]
  obtain ⟨α₀, hα₀⟩ := hmap_surj α
  obtain ⟨β₀, hβ₀⟩ := hmap_surj β
  obtain ⟨γ₀, hγ₀⟩ := hmap_surj γ
  let u := jacV0 E p x h₁ h₂ * α₀ + jacW1 E p x h₁ * β₀ + jacW2 E p x h₁ * γ₀
  have hu_map : MonoidAlgebra.mapDomainRingHom (ZMod p) π u = 1 := by
    dsimp [u]
    rw [map_add, map_add, map_mul, map_mul, map_mul,
      single_mapDomain_jacV0, single_mapDomain_jacW1, single_mapDomain_jacW2,
      hα₀, hβ₀, hγ₀, hunit]
  have hz_nilp : IsNilpotent (1 - u) :=
    ker_mapDomain_nilpotent_of_isPGroup π p hp hP (1 - u) (by rw [map_sub, map_one, hu_map, sub_self])
  have hu_unit : IsUnit u := by
    have h1 : u = 1 - (1 - u) := by abel
    rw [h1]
    exact hz_nilp.isUnit_one_sub
  obtain ⟨u_inv, hu_inv⟩ := hu_unit
  refine ⟨α₀ * (↑u_inv⁻¹ : MonoidAlgebra (ZMod p) E),
          β₀ * (↑u_inv⁻¹ : MonoidAlgebra (ZMod p) E),
          γ₀ * (↑u_inv⁻¹ : MonoidAlgebra (ZMod p) E), ?_⟩
  have hfact : jacV0 E p x h₁ h₂ * (α₀ * ↑u_inv⁻¹) + jacW1 E p x h₁ * (β₀ * ↑u_inv⁻¹) +
      jacW2 E p x h₁ * (γ₀ * ↑u_inv⁻¹) = u * ↑u_inv⁻¹ := by
    dsimp [u]; noncomm_ring
  rw [hfact, ← hu_inv, Units.mul_inv]

/-! Part 3: Full p-group lifting by induction on |π.ker| -/

private lemma lift_witness_of_isPGroup :
    ∀ m : ℕ, ∀ {E S : Type} [Group E] [Group S] [Finite E] [Finite S]
      (π : E →* S) (_hsurj : Function.Surjective π)
      (p : ℕ) (_hp : p.Prime) (_hP : IsPGroup p π.ker) (_hcard : Nat.card π.ker = m)
      (x h₁ h₂ : S)
      (_hrel : x * (h₁ * x * h₁⁻¹) * x⁻¹ * (h₁ * x * h₁⁻¹)⁻¹ = h₂ * x * h₂⁻¹)
      (_hunit : ∃ α β γ : MonoidAlgebra (ZMod p) S,
        jacV0 S p x h₁ h₂ * α + jacW1 S p x h₁ * β + jacW2 S p x h₁ * γ = 1),
      ∃ x' h₁' h₂' : E,
        π x' = x ∧ π h₁' = h₁ ∧ π h₂' = h₂ ∧
        x' * (h₁' * x' * h₁'⁻¹) * x'⁻¹ * (h₁' * x' * h₁'⁻¹)⁻¹ = h₂' * x' * h₂'⁻¹ := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E S _ _ _ _ π hsurj p hp hP hcard x h₁ h₂ hrel hunit
    by_cases htriv : Nat.card π.ker ≤ 1
    · haveI : Subsingleton π.ker := Finite.card_le_one_iff_subsingleton.mp htriv
      have hinj : Function.Injective π := by
        rw [← MonoidHom.ker_eq_bot_iff]
        ext g
        simp only [Subgroup.mem_bot]
        exact ⟨fun hg => congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : π.ker) 1),
          fun hg => hg ▸ π.ker.one_mem⟩
      obtain ⟨x', hx'⟩ := hsurj x
      obtain ⟨h₁', hh₁'⟩ := hsurj h₁
      obtain ⟨h₂', hh₂'⟩ := hsurj h₂
      refine ⟨x', h₁', h₂', hx', hh₁', hh₂', hinj ?_⟩
      simp only [map_mul, map_inv, hx', hh₁', hh₂', hrel]
    · push_neg at htriv
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : Nontrivial π.ker := Finite.one_lt_card_iff_nontrivial.mp htriv
      have hZnt : Nontrivial (Subgroup.center π.ker) := hP.center_nontrivial
      -- Define K = {g ∈ E | g ∈ Z(π.ker) ∧ g ^ p = 1} as a normal subgroup of E!
      let K : Subgroup E :=
        { carrier := {g : E | ∃ hg : g ∈ π.ker, (⟨g, hg⟩ : π.ker) ∈ Subgroup.center π.ker ∧ g ^ p = 1}
          mul_mem' := by
            rintro a b ⟨ha, haZ, hap⟩ ⟨hb, hbZ, hbp⟩
            have hab : a * b ∈ π.ker := π.ker.mul_mem ha hb
            refine ⟨hab, ?_, ?_⟩
            · exact (Subgroup.center π.ker).mul_mem haZ hbZ
            · have hcomm_ab : Commute a b :=
                (congrArg Subtype.val (Subgroup.mem_center_iff.mp haZ ⟨b, hb⟩)).symm
              rw [hcomm_ab.mul_pow, hap, hbp, mul_one]
          one_mem' := ⟨π.ker.one_mem, Subgroup.one_mem _, one_pow p⟩
          inv_mem' := by
            rintro a ⟨ha, haZ, hap⟩
            refine ⟨π.ker.inv_mem ha, Subgroup.inv_mem _ haZ, ?_⟩
            rw [inv_pow, hap, inv_one] }
      have hK_le : K ≤ π.ker := fun g ⟨hg, _, _⟩ => hg
      haveI hK_norm : K.Normal := by
        constructor
        rintro a ⟨ha, haZ, hap⟩ g
        have hga : g * a * g⁻¹ ∈ π.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, ha, mul_one, mul_inv_cancel]
        refine ⟨hga, ?_, ?_⟩
        · rw [Subgroup.mem_center_iff]
          rintro ⟨b, hb⟩
          ext
          have hb' : g⁻¹ * b * g ∈ π.ker := by
            rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hb, mul_one, inv_mul_cancel]
          have hc : (g⁻¹ * b * g) * a = a * (g⁻¹ * b * g) :=
            congrArg Subtype.val (Subgroup.mem_center_iff.mp haZ ⟨g⁻¹ * b * g, hb'⟩)
          calc b * (g * a * g⁻¹)
              = g * ((g⁻¹ * b * g) * a) * g⁻¹ := by group
            _ = g * (a * (g⁻¹ * b * g)) * g⁻¹ := by rw [hc]
            _ = (g * a * g⁻¹) * b := by group
        · have hcpow : ∀ j : ℕ, (g * a * g⁻¹) ^ j = g * a ^ j * g⁻¹ := by
            intro j
            induction j with
            | zero => simp
            | succ j ih => rw [pow_succ, pow_succ, ih]; group
          change (g * a * g⁻¹) ^ p = 1
          rw [hcpow p, hap, mul_one, mul_inv_cancel]
      -- K is nontrivial (by Cauchy's theorem on Z(π.ker))
      have hK_nt : Nontrivial K := by
        have hZp : IsPGroup p (Subgroup.center π.ker) := hP.to_subgroup (Subgroup.center π.ker)
        have hZcard : 1 < Nat.card (Subgroup.center π.ker) :=
          Finite.one_lt_card_iff_nontrivial.mpr hZnt
        have hpdvd : p ∣ Nat.card (Subgroup.center π.ker) := by
          obtain ⟨k, hk⟩ := (IsPGroup.iff_card (G := Subgroup.center π.ker)).mp hZp
          cases k with
          | zero => rw [hk, pow_zero] at hZcard; omega
          | succ k => rw [hk, pow_succ]; exact dvd_mul_left p _
        haveI : Fintype (Subgroup.center π.ker) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at hpdvd
        obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card p hpdvd
        have hcp : c.1.1 ^ p = 1 := by
          have : c ^ p = 1 := by rw [← hc_ord]; exact pow_orderOf_eq_one c
          exact congrArg (fun u => u.1.1) this
        have hcne : c.1.1 ≠ 1 := by
          intro h1
          have : c = 1 := Subtype.ext (Subtype.ext h1)
          rw [this, orderOf_one] at hc_ord
          exact hp.ne_one hc_ord.symm
        exact ⟨⟨⟨c.1.1, c.1.2, c.2, hcp⟩, 1, fun h => hcne (congrArg Subtype.val h)⟩⟩
      -- Factor π through E ⧸ K →* S
      let π' : (E ⧸ K) →* S := QuotientGroup.lift K π (fun g hg => hK_le hg)
      have hπ'_surj : Function.Surjective π' := by
        intro s
        obtain ⟨e, rfl⟩ := hsurj s
        exact ⟨QuotientGroup.mk' K e, rfl⟩
      -- π'.ker is the image of π.ker in E ⧸ K, hence a smaller p-group!
      have hker'_eq : π'.ker = π.ker.map (QuotientGroup.mk' K) := by
        ext q
        induction q using QuotientGroup.induction_on with
        | H e =>
          simp only [MonoidHom.mem_ker, Subgroup.mem_map, QuotientGroup.mk'_apply,
            QuotientGroup.lift_mk]
          constructor
          · intro he; exact ⟨e, he, rfl⟩
          · rintro ⟨e', he', heq⟩
            have hdiff : e'⁻¹ * e ∈ K := QuotientGroup.eq.mp heq
            have h1 : e = e' * (e'⁻¹ * e) := by group
            rw [h1]
            exact π.ker.mul_mem he' (hK_le hdiff)
      have hP' : IsPGroup p π'.ker := by
        rw [hker'_eq]
        exact hP.map (QuotientGroup.mk' K)
      have hcard_lt : Nat.card π'.ker < m := by
        rw [← hcard]
        -- |π.ker| = |K| * |π'.ker|
        let f : π.ker →* π'.ker :=
          { toFun := fun g => ⟨QuotientGroup.mk' K g.1, by
              rw [MonoidHom.mem_ker]; exact g.2⟩
            map_one' := by ext; simp
            map_mul' := fun a b => by ext; simp }
        have hf_surj : Function.Surjective f := by
          rintro ⟨q, hq⟩
          rw [hker'_eq] at hq
          rcases hq with ⟨e, he, rfl⟩
          exact ⟨⟨e, he⟩, rfl⟩
        have hker_f : Nat.card f.ker = Nat.card K := by
          refine Nat.card_congr
            { toFun := fun x => ⟨x.1.1, by
                have := x.2
                rw [MonoidHom.mem_ker] at this
                exact (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val this)⟩
              invFun := fun y => ⟨⟨y.1, hK_le y.2⟩, by
                rw [MonoidHom.mem_ker]
                ext
                exact (QuotientGroup.eq_one_iff y.1).mpr y.2⟩
              left_inv := fun x => by ext; rfl
              right_inv := fun y => by ext; rfl }
        have hmul : Nat.card f.ker * Nat.card π'.ker = Nat.card π.ker := by
          have e := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
          rw [← Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card, Subgroup.card_mul_index f.ker]
        rw [hker_f] at hmul
        have hK1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr hK_nt
        have hpos : 0 < Nat.card π'.ker := Nat.card_pos
        nlinarith
      -- Apply induction hypothesis to π' : E ⧸ K →* S!
      obtain ⟨xq, h1q, h2q, hxq, hh1q, hh2q, hrelq⟩ :=
        ih (Nat.card π'.ker) hcard_lt π' hπ'_surj p hp hP' rfl x h₁ h₂ hrel hunit
      -- Lift unit ideal from S to E ⧸ K using Nakayama (Part 2)!
      rcases hunit with ⟨α, β, γ, hunit_eq⟩
      obtain ⟨α', β', γ', hunit'⟩ :=
        lift_unit_ideal_of_isPGroup π' hπ'_surj p hp hP' xq h1q h2q α β γ
          (by rw [hxq, hh1q, hh2q]; exact hunit_eq)
      -- Lift witness from E ⧸ K to E across elementary abelian p-kernel K (Part 1)!
      have hK_comm : ∀ a b : (QuotientGroup.mk' K).ker, a * b = b * a := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rw [QuotientGroup.ker_mk'] at ha hb
        rcases ha with ⟨haP, haZ, _⟩
        rcases hb with ⟨hbP, _, _⟩
        ext
        exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp haZ ⟨b, hbP⟩)).symm
      have hK_exp : ∀ a : (QuotientGroup.mk' K).ker, a ^ p = 1 := by
        rintro ⟨a, ha⟩
        rw [QuotientGroup.ker_mk'] at ha
        rcases ha with ⟨_, _, hap⟩
        ext; exact hap
      obtain ⟨x', h₁', h₂', hx', hh₁', hh₂', hrel'⟩ :=
        lift_abelian_p (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) p hp
          hK_comm hK_exp xq h1q h2q hrelq α' β' γ' hunit'
      refine ⟨x', h₁', h₂', ?_, ?_, ?_, hrel'⟩
      · change π' (QuotientGroup.mk' K x') = x; rw [hx', hxq]
      · change π' (QuotientGroup.mk' K h₁') = h₁; rw [hh₁', hh1q]
      · change π' (QuotientGroup.mk' K h₂') = h₂; rw [hh₂', hh2q]

/-! Part 4: Nilpotent gluing via Sylow decomposition (proof of H3) -/

theorem H3_proof : H3 := by
  classical
  intro H _ _ N hNnorm hNil hPrimes hSmooth
  rcases hSmooth with ⟨xS, h₁S, h₂S, hxSne, hrelS, hunitS⟩
  -- For each prime p dividing |N|, let P_p be the unique (normal) Sylow p-subgroup of N,
  -- and let Q_p be the Hall p'-subgroup of N (product of all P_q for q ≠ p), normal in H!
  -- Actually, even simpler: induce on the number of distinct prime factors of |N|!
  -- Wait: induction on |N.primeFactors| is EVEN CLEANER than arbitrary Finset CRT!!
  -- Let's check!
  -- Suppose N = P × M where P ∈ Syl_p(N) and M = ⨆_{q ≠ p} P_q (both characteristic in N, hence normal in H!).
  -- Since P ∩ M = ⊥ and P * M = N:
  --   1) Lift (xS, h₁S, h₂S) across H ⧸ M → H ⧸ N (kernel N ⧸ M ≅ P is a p-group!) -> (x₁, h₁₁, h₂₁) in H ⧸ M!
  --   2) By induction on card(primeFactors |N|), lift (xS, h₁S, h₂S) across H ⧸ P → H ⧸ N (kernel N ⧸ P ≅ M has strictly fewer prime factors!) -> (x₂, h₁₂, h₂₂) in H ⧸ P!
  --   3) Glue (x₁, x₂) ∈ (H ⧸ M) ×_{H ⧸ N} (H ⧸ P) ≅ H!!
  -- WHOA!! BINARY GLUING OF TWO COPRIME NORMAL SUBGROUPS P, M IS 20 LINES LONG!!
  suffices hmain : ∀ k : ℕ, ∀ (H : Type) [Group H] [Finite H] (N : Subgroup H) [N.Normal],
      Group.IsNilpotent N →
      (Nat.card N).primeFactors.card = k →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∣ Nat.card (H ⧸ N)) →
      ∀ xS h₁S h₂S : H ⧸ N,
        xS * (h₁S * xS * h₁S⁻¹) * xS⁻¹ * (h₁S * xS * h₁S⁻¹)⁻¹ = h₂S * xS * h₂S⁻¹ →
        (∀ p : ℕ, p.Prime → p ∣ Nat.card (H ⧸ N) →
          ∃ α β γ : MonoidAlgebra (ZMod p) (H ⧸ N),
            jacV0 (H ⧸ N) p xS h₁S h₂S * α + jacW1 (H ⧸ N) p xS h₁S * β +
              jacW2 (H ⧸ N) p xS h₁S * γ = 1) →
        ∃ x h₁ h₂ : H,
          QuotientGroup.mk' N x = xS ∧ QuotientGroup.mk' N h₁ = h₁S ∧ QuotientGroup.mk' N h₂ = h₂S ∧
          x * (h₁ * x * h₁⁻¹) * x⁻¹ * (h₁ * x * h₁⁻¹)⁻¹ = h₂ * x * h₂⁻¹ by
    obtain ⟨x, h₁, h₂, hx, hh₁, hh₂, hrel⟩ :=
      hmain (Nat.card N).primeFactors.card H N hNil rfl hPrimes xS h₁S h₂S hrelS hunitS
    refine ⟨x, h₁ * x * h₁⁻¹, ?_, ?_, isConj_iff.mpr ⟨h₁, rfl⟩, isConj_iff.mpr ⟨h₂, hrel.symm⟩⟩
    · intro hx1; apply hxSne; rw [← hx, hx1, map_one]
    · intro hy1; apply hxSne
      have : x = 1 := by
        have := congrArg (fun u => h₁⁻¹ * u * h₁) hy1
        simpa [mul_assoc] using this
      rw [← hx, this, map_one]
  intro k
  induction k with
  | zero =>
    intro H _ _ N _ _ hpf _ xS h₁S h₂S hrelS _
    have hN1 : Nat.card N = 1 := by
      have hpos : 0 < Nat.card N := Nat.card_pos
      by_contra hne1
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ (Nat.card N).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hpos.ne'⟩
      rw [Finset.card_eq_zero.mp hpf] at hmem
      simp at hmem
    haveI : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hN1)
    have hinj : Function.Injective (QuotientGroup.mk' N) := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
      ext g
      simp only [Subgroup.mem_bot]
      exact ⟨fun hg => congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : N) 1),
        fun hg => hg ▸ N.one_mem⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N xS
    obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk'_surjective N h₁S
    obtain ⟨h₂, hh₂⟩ := QuotientGroup.mk'_surjective N h₂S
    exact ⟨x, h₁, h₂, hx, hh₁, hh₂, hinj (by simp only [map_mul, map_inv, hx, hh₁, hh₂, hrelS])⟩
  | succ k ih =>
    intro H _ _ N _ hNil hpf hPrimes xS h₁S h₂S hrelS hunitS
    have hpf_ne : (Nat.card N).primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hpf_ne
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hpdvdN : p ∣ Nat.card N := (Nat.mem_primeFactors.mp hp_mem).2.1
    haveI : Fact p.Prime := ⟨hp⟩
    have hSylNorm : ∀ {q : ℕ} [Fact q.Prime] (P : Sylow q N), P.toSubgroup.Normal := by
      intro q hq P
      have hiff := (Group.isNilpotent_of_finite_tfae (G := N)).out 0 3
      exact hiff.mp hNil q hq P
    let eSyl := Sylow.directProductOfNormal (G := N) hSylNorm
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow p N))
    let P_N : Subgroup N := P0.toSubgroup
    let M_N : Subgroup N :=
      { carrier := {n : N | (eSyl.symm n ⟨p, hp_mem⟩ P0).1 = 1}
        mul_mem' := fun {a b} ha hb => by
          change (eSyl.symm (a * b) ⟨p, hp_mem⟩ P0).1 = 1
          rw [map_mul, Pi.mul_apply, Pi.mul_apply, Subgroup.coe_mul, ha, hb, mul_one]
        one_mem' := by simp
        inv_mem' := fun {a} ha => by
          change (eSyl.symm a⁻¹ ⟨p, hp_mem⟩ P0).1 = 1
          rw [map_inv, Pi.inv_apply, Pi.inv_apply, Subgroup.coe_inv, ha, inv_one] }
    have hP_char : ∀ n : N, n ∈ P_N ↔ ∃ r : ℕ, n ^ (p ^ r) = 1 := by
      intro n
      constructor
      · intro hn
        obtain ⟨r, hr⟩ := P0.isPGroup' ⟨n, hn⟩
        exact ⟨r, congrArg Subtype.val hr⟩
      · rintro ⟨r, hr⟩
        have hp_cyc : IsPGroup p (Subgroup.zpowers n) := by
          intro ⟨y, hy⟩
          rcases hy with ⟨j, rfl⟩
          refine ⟨r, Subtype.ext ?_⟩
          change (n ^ j) ^ (p ^ r) = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hr, one_zpow]
        obtain ⟨P1, hle⟩ := hp_cyc.exists_le_sylow
        have huniq : Unique (Sylow p N) := Sylow.unique_of_normal P0 (hSylNorm P0)
        rw [Subsingleton.elim P1 P0] at hle
        exact hle (Subgroup.mem_zpowers n)
    have hM_char : ∀ n : N, n ∈ M_N ↔ Nat.Coprime (orderOf n) p := by
      intro n
      let f := eSyl.symm n
      have hn_eq : n = eSyl f := (eSyl.apply_symm_apply n).symm
      constructor
      · intro hn
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hpdvd
        have hord_f : ∀ q : (Nat.card N).primeFactors, ∀ Q : Sylow q.1 N,
            Nat.Coprime (orderOf (f q Q)) p := by
          intro q Q
          have hqprime : q.1.Prime := (Nat.mem_primeFactors.mp q.2).1
          haveI : Fact q.1.Prime := ⟨hqprime⟩
          by_cases hqp : q.1 = p
          · have hqeq : q = ⟨p, hp_mem⟩ := Subtype.ext hqp
            subst hqeq
            have huniq : Unique (Sylow p N) := Sylow.unique_of_normal P0 (hSylNorm P0)
            rw [Subsingleton.elim Q P0]
            have h1 : f ⟨p, hp_mem⟩ P0 = 1 := Subtype.ext hn
            rw [h1, orderOf_one]
            exact Nat.coprime_one_left p
          · have hQp : IsPGroup q.1 Q := Q.isPGroup'
            obtain ⟨r, hr⟩ := IsPGroup.iff_orderOf.mp hQp (f q Q)
            rw [hr]
            exact ((hqprime.coprime_iff_not_dvd).mpr (fun hd =>
              hqp ((hp.eq_one_or_self_of_dvd q.1 hd).resolve_left hqprime.ne_one))).pow_left r
        haveI : ∀ q : (Nat.card N).primeFactors, Fintype (Sylow q.1 N) := fun q => Fintype.ofFinite _
        let M_ord : ℕ := Finset.univ.prod (fun q : (Nat.card N).primeFactors =>
          Finset.univ.prod (fun Q : Sylow q.1 N => orderOf (f q Q)))
        have hM_cop : Nat.Coprime M_ord p := by
          apply Nat.Coprime.prod_left
          intro q _
          apply Nat.Coprime.prod_left
          intro Q _
          exact hord_f q Q
        have hf_pow : f ^ M_ord = 1 := by
          funext q Q
          simp only [Pi.pow_apply, Pi.one_apply]
          have hdvd : orderOf (f q Q) ∣ M_ord :=
            dvd_trans (Finset.dvd_prod_of_mem (fun Q : Sylow q.1 N => orderOf (f q Q)) (Finset.mem_univ Q))
              (Finset.dvd_prod_of_mem (fun q : (Nat.card N).primeFactors =>
                Finset.univ.prod (fun Q : Sylow q.1 N => orderOf (f q Q))) (Finset.mem_univ q))
          exact orderOf_dvd_iff_pow_eq_one.mp hdvd
        have hn_pow : n ^ M_ord = 1 := by
          rw [hn_eq, ← map_pow, hf_pow, map_one]
        have hord_dvd : orderOf n ∣ M_ord := orderOf_dvd_iff_pow_eq_one.mpr hn_pow
        exact (hp.coprime_iff_not_dvd.mp hM_cop.symm) (dvd_trans hpdvd hord_dvd)
      · intro hcop
        have hord_dvd : orderOf (f ⟨p, hp_mem⟩ P0) ∣ orderOf n := by
          rw [orderOf_dvd_iff_pow_eq_one]
          have : (f ^ orderOf n) ⟨p, hp_mem⟩ P0 = 1 := by
            have : f ^ orderOf n = 1 := by
              rw [← map_pow, pow_orderOf_eq_one, map_one]
            rw [this]; rfl
          exact this
        obtain ⟨r, hr⟩ := IsPGroup.iff_orderOf.mp P0.isPGroup' (f ⟨p, hp_mem⟩ P0)
        have hcop2 : Nat.Coprime (orderOf (f ⟨p, hp_mem⟩ P0)) (p ^ r) :=
          (hcop.coprime_dvd_left hord_dvd).pow_right r
        rw [hr, Nat.coprime_self] at hcop2
        have : orderOf (f ⟨p, hp_mem⟩ P0) = 1 := hr.trans hcop2
        exact congrArg Subtype.val (orderOf_eq_one_iff.mp this)
    -- Embed P_N and M_N into H; both are normal in H by order characterization!
    let P_H : Subgroup H := P_N.map N.subtype
    let M_H : Subgroup H := M_N.map N.subtype
    haveI hP_H_norm : P_H.Normal := by
      constructor
      rintro a ⟨na, hna, rfl⟩ g
      let na' : N := ⟨g * na.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance na.1 na.2 g⟩
      refine ⟨na', ?_, rfl⟩
      have hna' : na ∈ P_N := hna
      rw [hP_char] at hna'
      change na' ∈ P_N
      rw [hP_char]
      obtain ⟨r, hr⟩ := hna'
      refine ⟨r, Subtype.ext ?_⟩
      change (g * na.1 * g⁻¹) ^ p ^ r = 1
      have hcpow : ∀ j : ℕ, (g * na.1 * g⁻¹) ^ j = g * na.1 ^ j * g⁻¹ := by
        intro j; induction j with | zero => simp | succ j ih => rw [pow_succ, pow_succ, ih]; group
      rw [hcpow, show na.1 ^ p ^ r = 1 from congrArg Subtype.val hr, mul_one, mul_inv_cancel]
    haveI hM_H_norm : M_H.Normal := by
      constructor
      rintro a ⟨na, hna, rfl⟩ g
      let na' : N := ⟨g * na.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance na.1 na.2 g⟩
      refine ⟨na', ?_, rfl⟩
      have hna' : na ∈ M_N := hna
      rw [hM_char] at hna'
      change na' ∈ M_N
      rw [hM_char]
      have hord_eq : orderOf na' = orderOf na := by
        rw [← Subgroup.orderOf_coe na', ← Subgroup.orderOf_coe na]
        exact MulEquiv.orderOf_eq (MulAut.conj g) na.1
      rw [hord_eq]; exact hna'
    have hP_le_N : P_H ≤ N := fun _ ⟨na, _, h⟩ => h ▸ na.2
    have hM_le_N : M_H ≤ N := fun _ ⟨na, _, h⟩ => h ▸ na.2
    -- P_H ∩ M_H = ⊥ and P_H * M_H = N!
    have hPM_disj : ∀ x : H, x ∈ P_H → x ∈ M_H → x = 1 := by
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab : a = b := Subtype.ext hba.symm
      subst hab
      have ha' : a ∈ P_N := ha
      have hb' : a ∈ M_N := hb
      rw [hP_char] at ha'
      rw [hM_char] at hb'
      obtain ⟨r, hr⟩ := ha'
      have hdvd : orderOf a ∣ p ^ r := orderOf_dvd_iff_pow_eq_one.mpr hr
      have hcop : Nat.Coprime (orderOf a) (p ^ r) := hb'.pow_right r
      have h1 : orderOf a = 1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdvd
      exact congrArg Subtype.val (orderOf_eq_one_iff.mp h1)
    have hPM_mul : ∀ n : N, ∃ a ∈ P_H, ∃ b ∈ M_H, n.1 = a * b := by
      intro n
      let f := eSyl.symm n
      let fP : (q : (Nat.card N).primeFactors) → (Q : Sylow q.1 N) → Q :=
        fun q Q => if h : q = ⟨p, hp_mem⟩ then (by subst h; exact f ⟨p, hp_mem⟩ Q) else 1
      let fM : (q : (Nat.card N).primeFactors) → (Q : Sylow q.1 N) → Q :=
        fun q Q => if q = ⟨p, hp_mem⟩ then 1 else f q Q
      have hf_mul : f = fP * fM := by
        ext q Q
        simp only [Pi.mul_apply, fP, fM]
        by_cases hq : q = ⟨p, hp_mem⟩
        · subst hq; simp
        · simp [hq]
      let aN : N := eSyl fP
      let bN : N := eSyl fM
      have haP : aN ∈ P_N := by
        rw [hP_char]
        obtain ⟨r, hr⟩ := IsPGroup.iff_orderOf.mp P0.isPGroup' (f ⟨p, hp_mem⟩ P0)
        refine ⟨r, ?_⟩
        rw [show aN = eSyl fP from rfl, ← map_pow, ← map_one eSyl]
        congr 1
        funext q Q
        simp only [Pi.pow_apply, Pi.one_apply, fP]
        by_cases hq : q = ⟨p, hp_mem⟩
        · subst hq
          have huniq : Unique (Sylow p N) := Sylow.unique_of_normal P0 (hSylNorm P0)
          rw [Subsingleton.elim Q P0, dif_pos rfl]
          rw [← hr]; exact pow_orderOf_eq_one _
        · rw [dif_neg hq, one_pow]
      have hbM : bN ∈ M_N := by
        change (eSyl.symm (eSyl fM) ⟨p, hp_mem⟩ P0).1 = 1
        rw [eSyl.symm_apply_apply]
        simp [fM]
      refine ⟨aN.1, ⟨aN, haP, rfl⟩, bN.1, ⟨bN, hbM, rfl⟩, ?_⟩
      have : n = aN * bN := by
        calc n = eSyl f := (eSyl.apply_symm_apply n).symm
          _ = eSyl (fP * fM) := by rw [hf_mul]
          _ = aN * bN := map_mul eSyl fP fM
      exact congrArg Subtype.val this
    -- Step 1: Lift across π₁ : H ⧸ M_H →* H ⧸ N (kernel is a p-group!)
    let π₁ : (H ⧸ M_H) →* (H ⧸ N) :=
      QuotientGroup.lift M_H (QuotientGroup.mk' N) (fun g hg => (QuotientGroup.eq_one_iff g).mpr (hM_le_N hg))
    have hπ₁_surj : Function.Surjective π₁ := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g => exact ⟨QuotientGroup.mk' M_H g, rfl⟩
    have hπ₁_p : IsPGroup p π₁.ker := by
      rw [IsPGroup.iff_orderOf]
      rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hgN : g ∈ N := (QuotientGroup.eq_one_iff g).mp hq
        obtain ⟨a, haP, b, hbM, hab⟩ := hPM_mul ⟨g, hgN⟩
        rcases haP with ⟨aN, haN, rfl⟩
        obtain ⟨r, hr⟩ := (hP_char aN).mp haN
        have hq_eq : (QuotientGroup.mk' M_H g) = QuotientGroup.mk' M_H aN.1 := by
          have hb1 : QuotientGroup.mk' M_H b = 1 := (QuotientGroup.eq_one_iff b).mpr hbM
          rw [show g = aN.1 * b from hab, map_mul, hb1, mul_one]
        have hpow1 : (⟨QuotientGroup.mk' M_H g, hq⟩ : π₁.ker) ^ (p ^ r) = 1 := by
          ext
          change (QuotientGroup.mk' M_H g) ^ (p ^ r) = 1
          rw [hq_eq, ← map_pow, show aN.1 ^ p ^ r = 1 from congrArg Subtype.val hr, map_one]
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow1)
        exact ⟨j, hj⟩
    obtain ⟨x₁, h₁₁, h₂₁, hx₁, hh₁₁, hh₂₁, hrel₁⟩ :=
      lift_witness_of_isPGroup (Nat.card π₁.ker) π₁ hπ₁_surj p hp hπ₁_p rfl
        xS h₁S h₂S hrelS (hunitS p hp (hPrimes p hp hpdvdN))
    -- Step 2: Lift across π₂ : H ⧸ P_H →* H ⧸ N (kernel has k prime factors, apply ih!)
    let π₂ : (H ⧸ P_H) →* (H ⧸ N) :=
      QuotientGroup.lift P_H (QuotientGroup.mk' N) (fun g hg => (QuotientGroup.eq_one_iff g).mpr (hP_le_N hg))
    have hπ₂_surj : Function.Surjective π₂ := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g => exact ⟨QuotientGroup.mk' P_H g, rfl⟩
    let K₂ : Subgroup (H ⧸ P_H) := π₂.ker
    haveI : K₂.Normal := MonoidHom.normal_ker π₂
    -- K₂ ≃* M_N (via m ↦ mk' P_H m.1)!
    let fK₂ : M_N →* K₂ :=
      { toFun := fun m => ⟨QuotientGroup.mk' P_H m.1.1, by
          rw [MonoidHom.mem_ker]; exact (QuotientGroup.eq_one_iff m.1.1).mpr m.1.2⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp }
    let eK₂ : M_N ≃* K₂ :=
      MulEquiv.ofBijective fK₂
        ⟨by
          intro a b hab
          have hab' : QuotientGroup.mk' P_H a.1.1 = QuotientGroup.mk' P_H b.1.1 :=
            congrArg Subtype.val hab
          have h1 : QuotientGroup.mk' P_H (a.1.1⁻¹ * b.1.1) = 1 := by
            rw [map_mul, map_inv, hab', inv_mul_cancel]
          have hPmem : a.1.1⁻¹ * b.1.1 ∈ P_H := (QuotientGroup.eq_one_iff _).mp h1
          have hMmem : a.1.1⁻¹ * b.1.1 ∈ M_H :=
            ⟨a.1⁻¹ * b.1, M_N.mul_mem (M_N.inv_mem a.2) b.2, rfl⟩
          have h0 : a.1.1⁻¹ * b.1.1 = 1 := hPM_disj _ hPmem hMmem
          exact Subtype.ext (Subtype.ext (inv_mul_eq_one.mp h0)),
         by
          rintro ⟨q, hq⟩
          induction q using QuotientGroup.induction_on with
          | H g =>
            have hgN : g ∈ N := (QuotientGroup.eq_one_iff g).mp hq
            obtain ⟨a, haP, b, hbM, hab⟩ := hPM_mul ⟨g, hgN⟩
            rcases hbM with ⟨bN, hbN, rfl⟩
            refine ⟨⟨bN, hbN⟩, Subtype.ext ?_⟩
            have ha1 : QuotientGroup.mk' P_H a = 1 := (QuotientGroup.eq_one_iff a).mpr haP
            change QuotientGroup.mk' P_H bN.1 = QuotientGroup.mk' P_H g
            rw [show g = a * bN.1 from hab, map_mul, ha1, one_mul]⟩
    have hNilK₂ : Group.IsNilpotent K₂ :=
      Group.nilpotent_of_mulEquiv eK₂
    -- Prime factors of K₂ = primeFactors(|N|) \ {p}, so card = k!
    have hcard_K₂_mul : Nat.card P_N * Nat.card K₂ = Nat.card N := by
      rw [← Nat.card_congr eK₂.toEquiv]
      -- N ≃* P_N × M_N
      let fPM : P_N × M_N →* N :=
        { toFun := fun ⟨a, b⟩ => a.1 * b.1
          map_one' := mul_one 1
          map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
            -- P_N and M_N are normal in N with trivial intersection, so they commute!
            have hcomm_ab : b₁.1 * a₂.1 = a₂.1 * b₁.1 := by
              have hc1 : b₁.1 * a₂.1 * b₁.1⁻¹ * a₂.1⁻¹ ∈ P_N := by
                have h1 : b₁.1 * a₂.1 * b₁.1⁻¹ ∈ P_N :=
                  (hSylNorm P0).conj_mem a₂.1 a₂.2 b₁.1
                exact P_N.mul_mem h1 (P_N.inv_mem a₂.2)
              have hc2 : b₁.1 * a₂.1 * b₁.1⁻¹ * a₂.1⁻¹ ∈ M_N := by
                have hMnorm : M_N.Normal := by
                  constructor
                  intro u hu g
                  have := hM_H_norm.conj_mem u.1 ⟨u, hu, rfl⟩ g.1
                  rcases this with ⟨v, hv, hveq⟩
                  exact (Subtype.ext hveq.symm : g * u * g⁻¹ = v) ▸ hv
                have h2 : a₂.1 * b₁.1⁻¹ * a₂.1⁻¹ ∈ M_N :=
                  hMnorm.conj_mem b₁.1⁻¹ (M_N.inv_mem b₁.2) a₂.1
                have := M_N.mul_mem b₁.2 h2
                simpa [mul_assoc] using this
              have h0 : (b₁.1 * a₂.1 * b₁.1⁻¹ * a₂.1⁻¹).1 = 1 :=
                hPM_disj _ ⟨_, hc1, rfl⟩ ⟨_, hc2, rfl⟩
              have h0' : b₁.1 * a₂.1 * b₁.1⁻¹ * a₂.1⁻¹ = 1 := Subtype.ext h0
              calc b₁.1 * a₂.1 = (b₁.1 * a₂.1 * b₁.1⁻¹ * a₂.1⁻¹) * (a₂.1 * b₁.1) := by group
                _ = a₂.1 * b₁.1 := by rw [h0', one_mul]
            calc (a₁.1 * a₂.1) * (b₁.1 * b₂.1)
                = a₁.1 * (a₂.1 * b₁.1) * b₂.1 := by group
              _ = a₁.1 * (b₁.1 * a₂.1) * b₂.1 := by rw [hcomm_ab]
              _ = (a₁.1 * b₁.1) * (a₂.1 * b₂.1) := by group }
      let ePM : P_N × M_N ≃* N :=
        MulEquiv.ofBijective fPM
          ⟨by
            rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
            change a₁.1 * b₁.1 = a₂.1 * b₂.1 at h
            have h1 : (a₂.1⁻¹ * a₁.1).1 = (b₂.1 * b₁.1⁻¹).1 := by
              have : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
                calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
                  _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [h]
                  _ = b₂.1 * b₁.1⁻¹ := by group
              exact congrArg Subtype.val this
            have hPmem : (a₂.1⁻¹ * a₁.1).1 ∈ P_H := ⟨_, P_N.mul_mem (P_N.inv_mem a₂.2) a₁.2, rfl⟩
            have hMmem : (a₂.1⁻¹ * a₁.1).1 ∈ M_H := h1 ▸ ⟨_, M_N.mul_mem b₂.2 (M_N.inv_mem b₁.2), rfl⟩
            have h0 : (a₂.1⁻¹ * a₁.1).1 = 1 := hPM_disj _ hPmem hMmem
            have haeq : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp (Subtype.ext h0)).symm
            subst haeq
            exact Prod.ext rfl (Subtype.ext (mul_left_cancel h)),
           by
            intro n
            obtain ⟨a, ⟨aN, haN, rfl⟩, b, ⟨bN, hbN, rfl⟩, hab⟩ := hPM_mul n
            exact ⟨(⟨aN, haN⟩, ⟨bN, hbN⟩), Subtype.ext hab.symm⟩⟩
      rw [← Nat.card_prod, Nat.card_congr ePM.toEquiv]
    have hp_ndvd_K₂ : ¬ p ∣ Nat.card K₂ := by
      have hidx : ¬ p ∣ P0.toSubgroup.index := P0.not_dvd_index
      have hmul2 : Nat.card P_N * P0.toSubgroup.index = Nat.card N :=
        Subgroup.card_mul_index P0.toSubgroup
      have hpos : 0 < Nat.card P_N := Nat.card_pos
      have : Nat.card K₂ = P0.toSubgroup.index := by nlinarith
      rw [this]; exact hidx
    have hpf_K₂ : (Nat.card K₂).primeFactors = (Nat.card N).primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase]
      have hposK : Nat.card K₂ ≠ 0 := (Nat.card_pos (α := K₂)).ne'
      have hposN : Nat.card N ≠ 0 := (Nat.card_pos (α := N)).ne'
      constructor
      · rintro ⟨hq, hqdvd, _⟩
        refine ⟨?_, hq, dvd_trans hqdvd ⟨Nat.card P_N, by linarith⟩, hposN⟩
        rintro rfl; exact hp_ndvd_K₂ hqdvd
      · rintro ⟨hqne, hq, hqdvd, _⟩
        refine ⟨hq, ?_, hposK⟩
        rw [← hcard_K₂_mul] at hqdvd
        rcases hq.dvd_mul.mp hqdvd with h1 | h2
        · obtain ⟨r, hr⟩ := (IsPGroup.iff_card (G := P_N)).mp P0.isPGroup'
          rw [hr] at h1
          have := hq.dvd_of_dvd_pow h1
          exact absurd ((hp.eq_one_or_self_of_dvd q this).resolve_left hq.ne_one) hqne
        · exact h2
    have hpf_K₂_card : (Nat.card K₂).primeFactors.card = k := by
      rw [hpf_K₂, Finset.card_erase_of_mem hp_mem, hpf]
      omega
    -- Transfer (xS, h₁S, h₂S) across the canonical iso eQ : (H ⧸ P_H) ⧸ K₂ ≃* H ⧸ N!
    let eQ : ((H ⧸ P_H) ⧸ K₂) ≃* (H ⧸ N) :=
      QuotientGroup.quotientKerEquivOfSurjective π₂ hπ₂_surj
    have hPrimes₂ : ∀ q : ℕ, q.Prime → q ∣ Nat.card K₂ → q ∣ Nat.card ((H ⧸ P_H) ⧸ K₂) := by
      intro q hq hqdvd
      rw [Nat.card_congr eQ.toEquiv]
      exact hPrimes q hq (dvd_trans hqdvd ⟨Nat.card P_N, by linarith⟩)
    have hrelS₂ : eQ.symm xS * (eQ.symm h₁S * eQ.symm xS * (eQ.symm h₁S)⁻¹) * (eQ.symm xS)⁻¹ *
        (eQ.symm h₁S * eQ.symm xS * (eQ.symm h₁S)⁻¹)⁻¹ = eQ.symm h₂S * eQ.symm xS * (eQ.symm h₂S)⁻¹ := by
      apply eQ.injective
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hrelS]
    have hunitS₂ : ∀ q : ℕ, q.Prime → q ∣ Nat.card ((H ⧸ P_H) ⧸ K₂) →
        ∃ α β γ : MonoidAlgebra (ZMod q) ((H ⧸ P_H) ⧸ K₂),
          jacV0 _ q (eQ.symm xS) (eQ.symm h₁S) (eQ.symm h₂S) * α +
          jacW1 _ q (eQ.symm xS) (eQ.symm h₁S) * β +
          jacW2 _ q (eQ.symm xS) (eQ.symm h₁S) * γ = 1 := by
      intro q hq hqdvd
      rw [Nat.card_congr eQ.toEquiv] at hqdvd
      obtain ⟨α, β, γ, hu⟩ := hunitS q hq hqdvd
      let φ := MonoidAlgebra.mapDomainRingHom (ZMod q) eQ.symm.toMonoidHom
      refine ⟨φ α, φ β, φ γ, ?_⟩
      have := congrArg φ hu
      rw [map_add, map_add, map_mul, map_mul, map_mul, map_one,
        single_mapDomain_jacV0, single_mapDomain_jacW1, single_mapDomain_jacW2] at this
      exact this
    obtain ⟨x₂, h₁₂, h₂₂, hx₂, hh₁₂, hh₂₂, hrel₂⟩ :=
      ih (H ⧸ P_H) K₂ hNilK₂ hpf_K₂_card hPrimes₂
        (eQ.symm xS) (eQ.symm h₁S) (eQ.symm h₂S) hrelS₂ hunitS₂
    have hπ₂_eq : ∀ u : H ⧸ P_H, π₂ u = eQ (QuotientGroup.mk' K₂ u) := fun _ => rfl
    have hx₂' : π₂ x₂ = xS := by rw [hπ₂_eq, hx₂, eQ.apply_symm_apply]
    have hh₁₂' : π₂ h₁₂ = h₁S := by rw [hπ₂_eq, hh₁₂, eQ.apply_symm_apply]
    have hh₂₂' : π₂ h₂₂ = h₂S := by rw [hπ₂_eq, hh₂₂, eQ.apply_symm_apply]
    -- Step 3: Binary fiber-product gluing of (H ⧸ M_H) and (H ⧸ P_H) over H ⧸ N!
    have hglue : ∀ (u₁ : H ⧸ M_H) (u₂ : H ⧸ P_H), π₁ u₁ = π₂ u₂ →
        ∃ u : H, QuotientGroup.mk' M_H u = u₁ ∧ QuotientGroup.mk' P_H u = u₂ := by
      intro u₁ u₂ heq
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective M_H u₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective P_H u₂
      have hdiffN : g₁⁻¹ * g₂ ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' N (g₁⁻¹ * g₂) = 1
        have h12 : QuotientGroup.mk' N g₁ = QuotientGroup.mk' N g₂ := heq
        rw [map_mul, map_inv, h12, inv_mul_cancel]
      have hdiffN2 : g₂⁻¹ * g₁ ∈ N := by
        have := N.inv_mem hdiffN; simpa [mul_assoc] using this
      obtain ⟨a', ha'P, b', hb'M, hab'⟩ := hPM_mul ⟨g₂⁻¹ * g₁, hdiffN2⟩
      refine ⟨g₂ * a', ?_, ?_⟩
      · have heq1 : g₂ * a' = g₁ * b'⁻¹ := by
          have : g₂⁻¹ * g₁ = a' * b' := hab'
          calc g₂ * a' = g₂ * (a' * b') * b'⁻¹ := by group
            _ = g₂ * (g₂⁻¹ * g₁) * b'⁻¹ := by rw [← this]
            _ = g₁ * b'⁻¹ := by group
        have hb1 : QuotientGroup.mk' M_H b'⁻¹ = 1 :=
          (QuotientGroup.eq_one_iff b'⁻¹).mpr (M_H.inv_mem hb'M)
        rw [heq1, map_mul, hb1, mul_one]
      · have ha1 : QuotientGroup.mk' P_H a' = 1 := (QuotientGroup.eq_one_iff a').mpr ha'P
        rw [map_mul, ha1, mul_one]
    have hpair_inj : ∀ u v : H,
        QuotientGroup.mk' M_H u = QuotientGroup.mk' M_H v →
        QuotientGroup.mk' P_H u = QuotientGroup.mk' P_H v → u = v := by
      intro u v hM hP
      have h1m : QuotientGroup.mk' M_H (u⁻¹ * v) = 1 := by rw [map_mul, map_inv, hM, inv_mul_cancel]
      have h2m : QuotientGroup.mk' P_H (u⁻¹ * v) = 1 := by rw [map_mul, map_inv, hP, inv_mul_cancel]
      have h1 : u⁻¹ * v ∈ M_H := (QuotientGroup.eq_one_iff _).mp h1m
      have h2 : u⁻¹ * v ∈ P_H := (QuotientGroup.eq_one_iff _).mp h2m
      exact inv_mul_eq_one.mp (hPM_disj _ h2 h1)
    obtain ⟨x, hxM, hxP⟩ := hglue x₁ x₂ (hx₁.trans hx₂'.symm)
    obtain ⟨h₁, hh₁M, hh₁P⟩ := hglue h₁₁ h₁₂ (hh₁₁.trans hh₁₂'.symm)
    obtain ⟨h₂, hh₂M, hh₂P⟩ := hglue h₂₁ h₂₂ (hh₂₁.trans hh₂₂'.symm)
    refine ⟨x, h₁, h₂, ?_, ?_, ?_, ?_⟩
    · change π₁ (QuotientGroup.mk' M_H x) = xS; rw [hxM, hx₁]
    · change π₁ (QuotientGroup.mk' M_H h₁) = h₁S; rw [hh₁M, hh₁₁]
    · change π₁ (QuotientGroup.mk' M_H h₂) = h₂S; rw [hh₂M, hh₂₁]
    · apply hpair_inj
      · simp only [map_mul, map_inv, hxM, hh₁M, hh₂M, hrel₁]
      · simp only [map_mul, map_inv, hxP, hh₁P, hh₂P, hrel₂]

end OMA.P_mo_514726_R1_H3

theorem OMA.solution : OMA.R_mo_514726_R1.H3 := OMA.P_mo_514726_R1_H3.H3_proof
