import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open Set Filter Metric OMA.S_mo_496032

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-
Plan. The oriented conormal lift of a safe family is an isotopy of embedded Legendrian surfaces.
Sheaf quantization (Guillermou, Kashiwara and Schapira) carries sheaves along it. The fronts stay
immersed, so the degree of the microlocal stalk is constant.
* H1: compactly supported sheaves start as local systems on the closed bounded side. If the normal
  changed side, the constant sheaf would become an extension by zero from the open side, placed in
  degree minus one. Its cohomology has a class in degree two, but the bounded side has none.
* H2: local systems on each side, with the fibre at a point of the surface, are carried to local
  systems on the same side. Endomorphisms of the fibre functor give the group ring. This follows
  the argument of Shende for conormal tori of knots.
* H3: each side is an irreducible three-manifold with boundary (Howie; Howie and Short).
* H4: Waldhausen rigidity relative to the boundary, applied to the two sides, then smoothing.
Proved here: local indicability gives unique products and trivial units (Higman), a ring
isomorphism then gives a group isomorphism over the surface, and dilations about a fixed point
turn the ambient map into a chain of embedding segments.
-/

-- The family has a unit normal that points to the unbounded side at both ends.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Function.Injective (F 0) → Function.Injective (F 1) →
    OrdConnected ({t | ¬ Function.Injective (F t)} ∩ Icc 0 1) →
    let outer (f : S → E3) : Set E3 :=
      {p | p ∈ range f ∨ ¬ Bornology.IsBounded (connectedComponentIn (range f)ᶜ p)}
    ∃ ν : ℝ → S → E3,
      ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖ν t x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
        inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) ∧
      ∀ x, (∀ᶠ r : ℝ in 𝓝[>] 0, F 0 x + r • ν 0 x ∈ outer (F 0)) ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, F 1 x + r • ν 1 x ∈ outer (F 1)

-- On each closed side, the integral group ring of the fundamental group does not change,
-- together with the map from the group of the surface. The outer side is `b = true`.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Function.Injective (F 0) → Function.Injective (F 1) →
    OrdConnected ({t | ¬ Function.Injective (F t)} ∩ Icc 0 1) →
    ∀ (b : Bool) (s : S) (h₀ : Continuous (F 0)) (h₁ : Continuous (F 1)),
    let side (f : S → E3) : Set E3 := {p | p ∈ range f ∨
      (b = true ↔ ¬ Bornology.IsBounded (connectedComponentIn (range f)ᶜ p))}
    let i₀ : C(S, side (F 0)) := ⟨fun x => ⟨F 0 x, Or.inl (mem_range_self x)⟩, h₀.subtype_mk _⟩
    let i₁ : C(S, side (F 1)) := ⟨fun x => ⟨F 1 x, Or.inl (mem_range_self x)⟩, h₁.subtype_mk _⟩
    ∃ Ψ : MonoidAlgebra ℤ (FundamentalGroup (side (F 0)) (i₀ s)) ≃+*
        MonoidAlgebra ℤ (FundamentalGroup (side (F 1)) (i₁ s)),
      ∀ γ : FundamentalGroup S s,
        Ψ (MonoidAlgebra.single (FundamentalGroup.map i₀ s γ) 1) =
          MonoidAlgebra.single (FundamentalGroup.map i₁ s γ) 1

-- The group of each side is locally indicable.
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f : S → E3), IsImmersion f → Function.Injective f → ∀ b : Bool,
    let side : Set E3 := {p | p ∈ range f ∨
      (b = true ↔ ¬ Bornology.IsBounded (connectedComponentIn (range f)ᶜ p))}
    ∀ (p : side) (K : Subgroup (FundamentalGroup side p)), K.FG → K ≠ ⊥ →
      ∃ φ : K →* Multiplicative ℤ, φ ≠ 1

-- Rigidity of the two sides: group isomorphisms over the surface give an ambient map.
def H4 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (G ν : ℝ → S → E3), SmoothFamily G → (∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (G t)) →
    Function.Injective (G 0) → Function.Injective (G 1) →
    ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖ν t x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
      inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (G t) x v) = 0) →
    let side (b : Bool) (f : S → E3) : Set E3 := {p | p ∈ range f ∨
      (b = true ↔ ¬ Bornology.IsBounded (connectedComponentIn (range f)ᶜ p))}
    (∀ x, (∀ᶠ r : ℝ in 𝓝[>] 0, G 0 x + r • ν 0 x ∈ side true (G 0)) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, G 1 x + r • ν 1 x ∈ side true (G 1)) →
    ∀ (s : S) (h₀ : Continuous (G 0)) (h₁ : Continuous (G 1)),
    (∀ b : Bool,
      let i₀ : C(S, side b (G 0)) :=
        ⟨fun x => ⟨G 0 x, Or.inl (mem_range_self x)⟩, h₀.subtype_mk _⟩
      let i₁ : C(S, side b (G 1)) :=
        ⟨fun x => ⟨G 1 x, Or.inl (mem_range_self x)⟩, h₁.subtype_mk _⟩
      ∃ e : FundamentalGroup (side b (G 0)) (i₀ s) ≃* FundamentalGroup (side b (G 1)) (i₁ s),
        ∀ γ, e (FundamentalGroup.map i₀ s γ) = FundamentalGroup.map i₁ s γ) →
    ∃ (e : E3 → E3) (z : E3), e ∘ G 0 = G 1 ∧ ContDiff ℝ ∞ e ∧ Function.Injective e ∧
      (∀ x, Function.Injective (fderiv ℝ e x)) ∧ e =ᶠ[𝓝 z] id


section Algebra

variable {G G' : Type*} [Group G] [Group G']

-- Every nontrivial finitely generated subgroup maps nontrivially to the integers.
private theorem unique_of_indicable
    (h : ∀ K : Subgroup G, K.FG → K ≠ ⊥ → ∃ φ : K →* Multiplicative ℤ, φ ≠ 1) :
    UniqueProds G := by
  classical
  have key : ∀ n : ℕ, ∀ A B : Finset G, A.card + B.card = n → A.Nonempty → B.Nonempty →
      ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A B hn hA hB
    obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨b₀, hb₀⟩ := hB
    let T : Finset G := A.image (fun a => a₀⁻¹ * a) ∪ B.image (fun b => b * b₀⁻¹)
    let K : Subgroup G := Subgroup.closure (T : Set G)
    have hKA : ∀ a ∈ A, a₀⁻¹ * a ∈ K := fun a ha =>
      Subgroup.subset_closure (by
        simp only [T, Finset.coe_union, Finset.coe_image]
        exact Or.inl ⟨a, ha, rfl⟩)
    have hKB : ∀ b ∈ B, b * b₀⁻¹ ∈ K := fun b hb =>
      Subgroup.subset_closure (by
        simp only [T, Finset.coe_union, Finset.coe_image]
        exact Or.inr ⟨b, hb, rfl⟩)
    by_cases hK : K = ⊥
    · refine ⟨a₀, ha₀, b₀, hb₀, ?_⟩
      intro a b ha hb _
      have h₁ := hKA a ha
      have h₂ := hKB b hb
      rw [hK, Subgroup.mem_bot] at h₁ h₂
      exact ⟨(inv_mul_eq_one.mp h₁).symm, mul_inv_eq_one.mp h₂⟩
    · obtain ⟨φ, hφ⟩ := h K ⟨T, rfl⟩ hK
      let p : G → ℤ := fun a => if ha : a₀⁻¹ * a ∈ K then (φ ⟨_, ha⟩).toAdd else 0
      let q : G → ℤ := fun b => if hb : b * b₀⁻¹ ∈ K then (φ ⟨_, hb⟩).toAdd else 0
      have hpq : ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a * b = a' * b' →
          p a + q b = p a' + q b' := by
        intro a ha b hb a' ha' b' hb' he
        simp only [p, q, dif_pos (hKA a ha), dif_pos (hKB b hb), dif_pos (hKA a' ha'),
          dif_pos (hKB b' hb'), ← toAdd_mul, ← map_mul]
        congr 2
        apply Subtype.ext
        change a₀⁻¹ * a * (b * b₀⁻¹) = a₀⁻¹ * a' * (b' * b₀⁻¹)
        calc
          _ = a₀⁻¹ * (a * b) * b₀⁻¹ := by group
          _ = a₀⁻¹ * (a' * b') * b₀⁻¹ := by rw [he]
          _ = _ := by group
      obtain ⟨a₁, ha₁, hmaxA⟩ := A.exists_max_image p ⟨a₀, ha₀⟩
      obtain ⟨b₁, hb₁, hmaxB⟩ := B.exists_max_image q ⟨b₀, hb₀⟩
      let A' := A.filter (fun a => p a = p a₁)
      let B' := B.filter (fun b => q b = q b₁)
      have hreduce : (∃ a ∈ A', ∃ b ∈ B', UniqueMul A' B' a b) →
          ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b := by
        rintro ⟨a, ha, b, hb, hu⟩
        obtain ⟨haA, hap⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbB, hbq⟩ := Finset.mem_filter.mp hb
        refine ⟨a, haA, b, hbB, ?_⟩
        intro x y hx hy he
        have hs := hpq x hx y hy a haA b hbB he
        have h₁ := hmaxA x hx
        have h₂ := hmaxB y hy
        exact hu (Finset.mem_filter.mpr ⟨hx, by omega⟩) (Finset.mem_filter.mpr ⟨hy, by omega⟩) he
      apply hreduce
      have hA' : A'.Nonempty := ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, rfl⟩⟩
      have hB' : B'.Nonempty := ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, rfl⟩⟩
      have hlt : A'.card + B'.card < n := by
        have h₁ : A'.card ≤ A.card := Finset.card_filter_le _ _
        have h₂ : B'.card ≤ B.card := Finset.card_filter_le _ _
        by_contra hge
        have hAe : A' = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hBe : B' = B := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hp₀ : p a₀ = 0 := by
          have hm : a₀⁻¹ * a₀ ∈ K := hKA a₀ ha₀
          have : (⟨_, hm⟩ : K) = 1 := Subtype.ext (inv_mul_cancel a₀)
          simp only [p, dif_pos hm, this, map_one, toAdd_one]
        have hq₀ : q b₀ = 0 := by
          have hm : b₀ * b₀⁻¹ ∈ K := hKB b₀ hb₀
          have : (⟨_, hm⟩ : K) = 1 := Subtype.ext (mul_inv_cancel b₀)
          simp only [q, dif_pos hm, this, map_one, toAdd_one]
        have hpc : ∀ a ∈ A, p a = 0 := fun a ha => by
          have h₁ := (Finset.mem_filter.mp (hAe ▸ ha : a ∈ A')).2
          have h₂ := (Finset.mem_filter.mp (hAe ▸ ha₀ : a₀ ∈ A')).2
          omega
        have hqc : ∀ b ∈ B, q b = 0 := fun b hb => by
          have h₁ := (Finset.mem_filter.mp (hBe ▸ hb : b ∈ B')).2
          have h₂ := (Finset.mem_filter.mp (hBe ▸ hb₀ : b₀ ∈ B')).2
          omega
        apply hφ
        ext ⟨x, hx⟩
        have hall : ∀ y (hy : y ∈ K), φ ⟨y, hy⟩ = 1 := by
          intro y hy
          refine Subgroup.closure_induction (p := fun y hy => φ ⟨y, hy⟩ = 1) ?_ ?_ ?_ ?_ hy
          · intro z hz
            have hz' : z ∈ T := hz
            rcases Finset.mem_union.mp hz' with hz' | hz'
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz'
              have hpa := hpc a ha
              simp only [p, dif_pos (hKA a ha)] at hpa
              exact toAdd_eq_zero.mp hpa
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz'
              have hqb := hqc b hb
              simp only [q, dif_pos (hKB b hb)] at hqb
              exact toAdd_eq_zero.mp hqb
          · exact map_one φ
          · intro a b ha hb h₁ h₂
            have hm := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
            rw [h₁, h₂, one_mul] at hm
            exact hm
          · intro a ha h₁
            have hm := map_inv φ ⟨a, ha⟩
            rw [h₁, inv_one] at hm
            exact hm
        exact congrArg Multiplicative.toAdd (hall x hx)
      exact ih _ hlt A' B' rfl hA' hB'
  exact ⟨fun {A B} hA hB => key _ A B rfl hA hB⟩

-- Higman: the integral group ring then has only trivial units.
private theorem trivial_units [UniqueProds G] {u v : MonoidAlgebra ℤ G}
    (huv : u * v = 1) : ∃ g : G, ∃ c : ℤ, c ≠ 0 ∧ u = MonoidAlgebra.single g c := by
  classical
  have : TwoUniqueProds G := UniqueProds.toTwoUniqueProds_of_group
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at huv
    exact zero_ne_one huv
  have hv : v ≠ 0 := by
    rintro rfl
    rw [mul_zero] at huv
    exact zero_ne_one huv
  have hus : u.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (MonoidAlgebra.coeff_eq_zero.not.mpr hu)
  have hvs : v.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (MonoidAlgebra.coeff_eq_zero.not.mpr hv)
  have hcard : u.coeff.support.card = 1 := by
    by_contra hne
    have h1 := hus.card_pos
    have h2 := hvs.card_pos
    have hlt : 1 < u.coeff.support.card * v.coeff.support.card :=
      lt_of_lt_of_le (by omega : 1 < u.coeff.support.card) (Nat.le_mul_of_pos_right _ h2)
    obtain ⟨p, hp, q, hq, hpq, hup, huq⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hlt
    have one_of {r : G × G} (hr : r ∈ u.coeff.support ×ˢ v.coeff.support)
        (hm : UniqueMul u.coeff.support v.coeff.support r.1 r.2) : r.1 * r.2 = 1 := by
      by_contra hr1
      have hc := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hm
      rw [huv, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hr1] at hc
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hr
      exact mul_ne_zero (Finsupp.mem_support_iff.mp h₁) (Finsupp.mem_support_iff.mp h₂) hc.symm
    have he := (one_of hp hup).trans (one_of hq huq).symm
    have hh := huq (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2 he
    exact hpq (Prod.ext hh.1 hh.2)
  obtain ⟨g, c, hc, hs⟩ := Finsupp.card_support_eq_one'.mp hcard
  exact ⟨g, c, hc, MonoidAlgebra.coeff_injective hs⟩

private theorem single_inj {H : Type*} {a b : H} {c d : ℤ} (hc : c ≠ 0)
    (hs : (MonoidAlgebra.single a c : MonoidAlgebra ℤ H) = MonoidAlgebra.single b d) :
    a = b := by
  have hs' := congrArg MonoidAlgebra.coeff hs
  rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at hs'
  rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hs' with ⟨hab, _⟩ | ⟨hc', _⟩
  · exact hab
  · exact (hc hc').elim

private theorem group_iso_of_ring_iso
    (h : ∀ K : Subgroup G, K.FG → K ≠ ⊥ → ∃ φ : K →* Multiplicative ℤ, φ ≠ 1)
    (h' : ∀ K : Subgroup G', K.FG → K ≠ ⊥ → ∃ φ : K →* Multiplicative ℤ, φ ≠ 1)
    (Ψ : MonoidAlgebra ℤ G ≃+* MonoidAlgebra ℤ G') :
    ∃ e : G ≃* G', ∀ g g', Ψ (MonoidAlgebra.single g 1) = MonoidAlgebra.single g' 1 →
      e g = g' := by
  have := unique_of_indicable h
  have := unique_of_indicable h'
  have fwd (g : G) : ∃ g' : G', ∃ c : ℤ, c ≠ 0 ∧
      Ψ (MonoidAlgebra.single g 1) = MonoidAlgebra.single g' c := by
    apply trivial_units (v := Ψ (MonoidAlgebra.single g⁻¹ 1))
    rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
      ← MonoidAlgebra.one_def, map_one]
  have bwd (g : G') : ∃ g' : G, ∃ c : ℤ, c ≠ 0 ∧
      Ψ.symm (MonoidAlgebra.single g 1) = MonoidAlgebra.single g' c := by
    apply trivial_units (v := Ψ.symm (MonoidAlgebra.single g⁻¹ 1))
    rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
      ← MonoidAlgebra.one_def, map_one]
  choose a c hc ha using fwd
  choose b d hd hb using bwd
  have scale (g : G) (n : ℤ) :
      Ψ (MonoidAlgebra.single g n) = MonoidAlgebra.single (a g) (n * c g) := by
    have : (MonoidAlgebra.single g n : MonoidAlgebra ℤ G) = n • MonoidAlgebra.single g 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [this, map_zsmul, ha, MonoidAlgebra.smul_single, smul_eq_mul]
  have scale' (g : G') (n : ℤ) :
      Ψ.symm (MonoidAlgebra.single g n) = MonoidAlgebra.single (b g) (n * d g) := by
    have : (MonoidAlgebra.single g n : MonoidAlgebra ℤ G') = n • MonoidAlgebra.single g 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [this, map_zsmul, hb, MonoidAlgebra.smul_single, smul_eq_mul]
  refine ⟨{ toFun := a, invFun := b, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, ?_⟩
  · intro g
    have h1 := congrArg Ψ.symm (ha g)
    rw [Ψ.symm_apply_apply, scale'] at h1
    exact (single_inj one_ne_zero h1).symm
  · intro g
    have h1 := congrArg Ψ (hb g)
    rw [Ψ.apply_symm_apply, scale] at h1
    exact (single_inj one_ne_zero h1).symm
  · intro g k
    have h1 : Ψ (MonoidAlgebra.single (g * k) 1) =
        Ψ (MonoidAlgebra.single g 1) * Ψ (MonoidAlgebra.single k 1) := by
      rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
    rw [ha, ha, ha, MonoidAlgebra.single_mul_single] at h1
    exact single_inj (hc _) h1
  · intro g g' hg
    rw [ha] at hg
    exact single_inj (hc g) hg

end Algebra

section Ambient

private theorem local_secants :
  ∀ (g : unitInterval → E2 → E3) (t : unitInterval) (z : E2),
    (∀ᶠ p : unitInterval × E2 in 𝓝 (t, z), DifferentiableAt ℝ (g p.1) p.2) →
    ContinuousAt (fun p : unitInterval × E2 => fderiv ℝ (g p.1) p.2) (t, z) →
    Function.Injective (fderiv ℝ (g t) z) →
    ∃ r > 0, ∀ᶠ u in 𝓝 t, ∀ a ∈ ball z r, ∀ b ∈ ball z r,
      ‖(g u a - g u b) - (g t a - g t b)‖ ≤ (1 / 2 : ℝ) * ‖g t a - g t b‖ := by
  intro g t z hder hcont hinj
  let secant (f : E2 → E3) (x y : E2) := f x - f y
  change ∃ r > 0, ∀ᶠ u in 𝓝 t, ∀ a ∈ ball z r, ∀ b ∈ ball z r,
    ‖secant (g u) a b - secant (g t) a b‖ ≤ (1 / 2 : ℝ) * ‖secant (g t) a b‖
  let A := fderiv ℝ (g t) z
  have hinj' : Function.Injective A.toLinearMap := hinj
  obtain ⟨K, hK, hanti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj'
  let m : ℝ := (K : ℝ)⁻¹
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hm : 0 < m := inv_pos.mpr hK'
  have hlow (a b : E2) : m * ‖a - b‖ ≤ ‖A a - A b‖ := by
    have h := hanti.le_mul_dist a b
    change dist a b ≤ (K : ℝ) * dist (A a) (A b) at h
    rw [dist_eq_norm, dist_eq_norm] at h
    have hd : ‖a - b‖ / (K : ℝ) ≤ ‖A a - A b‖ :=
      (div_le_iff₀ hK').2 (by simpa only [mul_comm (K : ℝ)] using h)
    simpa only [m, div_eq_inv_mul] using hd
  have hnear : ∀ᶠ p : unitInterval × E2 in 𝓝 (t, z),
      DifferentiableAt ℝ (g p.1) p.2 ∧ ‖fderiv ℝ (g p.1) p.2 - A‖ ≤ m / 8 := by
    have hnorm : ContinuousAt (fun p : unitInterval × E2 => ‖fderiv ℝ (g p.1) p.2 - A‖) (t,z) :=
      (hcont.sub continuousAt_const).norm
    have hpos : 0 < m / 8 := by positivity
    have he := hnorm.eventually_lt continuousAt_const (show ‖fderiv ℝ (g t) z - A‖ < m / 8 by
      simpa [A] using hpos)
    exact hder.and (he.mono fun _ hp => hp.le)
  obtain ⟨U, hU, V, hV, hnear⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, ?_⟩
  have ht := mem_of_mem_nhds hU
  have approx (u) (hu : u ∈ U) (a b) (ha : a ∈ ball z r) (hb : b ∈ ball z r) :
      ‖secant (g u) a b - (A a - A b)‖ ≤ (m / 8) * ‖a - b‖ := by
    have hmean := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := fun c => g u c - A c) (f' := fun c => fderiv ℝ (g u) c - A)
      (fun c hc => (((hnear (show (u, c) ∈ U ×ˢ V from ⟨hu, hball hc⟩)).1.hasFDerivAt).sub
        A.hasFDerivAt).hasFDerivWithinAt)
      (fun c hc => (hnear (show (u, c) ∈ U ×ˢ V from ⟨hu, hball hc⟩)).2) hb ha
    have he : (g u a - A a) - (g u b - A b) = secant (g u) a b - (A a - A b) := by
      unfold secant
      abel
    rw [he] at hmean
    exact hmean
  filter_upwards [hU] with u hu a ha b hb
  have h₀ := approx t ht a b ha hb
  have h₁ := approx u hu a b ha hb
  have h₂ := norm_sub_le (secant (g u) a b - (A a - A b))
    (secant (g t) a b - (A a - A b))
  have h₄ := norm_le_norm_add_norm_sub (secant (g t) a b) (A a - A b)
  rw [sub_sub_sub_cancel_right] at h₂
  nlinarith [hlow a b, mul_nonneg hm.le (norm_nonneg (a - b))]

set_option maxHeartbeats 800000 in
private theorem uniform_secants :
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    (g : unitInterval → X → E3) (t : unitInterval),
    Continuous (fun p : unitInterval × X => g p.1 p.2) →
    Function.Injective (g t) →
    (∀ x : X, ∃ V ∈ 𝓝 x, ∀ᶠ u in 𝓝 t, ∀ a ∈ V, ∀ b ∈ V,
      ‖(g u a - g u b) - (g t a - g t b)‖ ≤ (1 / 2 : ℝ) * ‖g t a - g t b‖) →
    ∀ᶠ u in 𝓝 t, ∀ x y,
      ‖(g u x - g u y) - (g t x - g t y)‖ ≤ (1 / 2 : ℝ) * ‖g t x - g t y‖ := by
  intro X _ _ g t hcont hinj hlocal
  let secant (f : X → E3) (x y : X) := f x - f y
  let closeSecants (f h : X → E3) (x y : X) :=
    ‖secant h x y - secant f x y‖ ≤ (1 / 2 : ℝ) * ‖secant f x y‖
  have h : (∀ᶠ u in 𝓝 t, ∀ p ∈ (univ : Set (X × X)),
      closeSecants (g t) (g u) p.1 p.2) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨x, y⟩ -
    by_cases hxy : x = y
    · subst y
      obtain ⟨V, hV, hnear⟩ := hlocal x
      exact Filter.mem_of_superset (prod_mem_nhds hnear (prod_mem_nhds hV hV)) fun p hp =>
        hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
    · have hf : Continuous (fun p : unitInterval × (X × X) => secant (g t) p.2.1 p.2.2) :=
        (hcont.comp (continuous_const.prodMk continuous_snd.fst)).sub
          (hcont.comp (continuous_const.prodMk continuous_snd.snd))
      have hg : Continuous (fun p : unitInterval × (X × X) => secant (g p.1) p.2.1 p.2.2) :=
        (hcont.comp (continuous_fst.prodMk continuous_snd.fst)).sub
          (hcont.comp (continuous_fst.prodMk continuous_snd.snd))
      have hpos : 0 < ‖secant (g t) x y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hxy))
      have hlt : ‖secant (g t) x y - secant (g t) x y‖ <
          (1 / 2 : ℝ) * ‖secant (g t) x y‖ := by
        rw [sub_self, norm_zero]
        exact mul_pos (by norm_num) hpos
      have hbound : Continuous (fun p : unitInterval × (X × X) =>
          (1 / 2 : ℝ) * ‖secant (g t) p.2.1 p.2.2‖) := continuous_const.mul hf.norm
      have hnear : ∀ᶠ p : unitInterval × (X × X) in 𝓝 (t, x, y),
          ‖secant (g p.1) p.2.1 p.2.2 - secant (g t) p.2.1 p.2.2‖ <
            (1 / 2 : ℝ) * ‖secant (g t) p.2.1 p.2.2‖ :=
        (hg.sub hf).norm.continuousAt.eventually_lt hbound.continuousAt hlt
      exact hnear.mono fun _ hp => hp.le
  exact h.mono fun u hu x y => hu (x, y) (mem_univ _)

private noncomputable def dilate (e : E3 → E3) (z : E3) (t : ℝ) (x : E3) : E3 :=
  if t = 0 then x else z + t⁻¹ • (e (z + t • (x - z)) - z)

private theorem dilate_smooth (e : E3 → E3) (z : E3) (he : ContDiff ℝ ∞ e)
    (hfixed : e =ᶠ[𝓝 z] id) :
    ContDiff ℝ ∞ (fun p : ℝ × E3 => dilate e z p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, x⟩
  let q (p : ℝ × E3) := z + p.1 • (p.2 - z)
  have hq : ContDiff ℝ ∞ q :=
    contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))
  by_cases ht : t = 0
  · subst t
    have hz : q (0,x) = z := by simp [q]
    have hnear := hq.continuous.continuousAt (x := (0, x))
    rw [← hz] at hfixed
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [hnear.tendsto.eventually hfixed] with p hp
    change e (q p) = q p at hp
    by_cases hp₀ : p.1 = 0
    · simp [dilate, hp₀]
    · change e (z + p.1 • (p.2-z)) = z + p.1 • (p.2-z) at hp
      simp [dilate, hp₀, hp, smul_smul]
  · have hinv : ContDiffAt ℝ ∞ (fun p : ℝ × E3 => p.1⁻¹) (t,x) :=
      contDiffAt_fst.inv ht
    have hex : ContDiffAt ℝ ∞
        (fun p : ℝ × E3 => z + p.1⁻¹ • (e (q p) - z)) (t,x) :=
      contDiffAt_const.add (hinv.smul ((he.comp hq).contDiffAt.sub contDiffAt_const))
    apply hex.congr_of_eventuallyEq
    have hn : ∀ᶠ p : ℝ × E3 in 𝓝 (t,x), p.1 ≠ 0 :=
      continuous_fst.continuousAt.tendsto.eventually
        (isOpen_ne.mem_nhds (show t ∈ {a : ℝ | a ≠ 0} from ht))
    exact hn.mono fun p hp => if_neg hp

private theorem dilate_inj (e : E3 → E3) (z : E3) (he : Function.Injective e) (t : ℝ) :
    Function.Injective (dilate e z t) := by
  by_cases ht : t = 0
  · subst t
    intro x y h
    simpa [dilate] using h
  · intro x y hxy
    simp only [dilate, if_neg ht, add_right_inj] at hxy
    have h1 := (smul_right_injective E3 (inv_ne_zero ht)) hxy
    have h2 : e (z + t • (x-z)) = e (z + t • (y-z)) := sub_left_inj.mp h1
    have h3 : t • (x-z) = t • (y-z) := by simpa only [add_right_inj] using he h2
    exact sub_left_inj.mp ((smul_right_injective E3 ht) h3)

private theorem dilate_deriv_inj (e : E3 → E3) (z : E3)
    (he : ContDiff ℝ ∞ e) (hder : ∀ x, Function.Injective (fderiv ℝ e x))
    (t : ℝ) (x : E3) : Function.Injective (fderiv ℝ (dilate e z t) x) := by
  by_cases ht : t = 0
  · subst t
    have hz : dilate e z 0 = id := by funext y; simp [dilate]
    rw [hz, fderiv_id]
    exact Function.injective_id
  · let P (y : E3) := z + t • (y-z)
    have hp : HasFDerivAt P (t • ContinuousLinearMap.id ℝ E3) x :=
      (((hasFDerivAt_id x).sub_const z).const_smul t).const_add z
    have h₁ := (he.differentiable (by simp) (P x)).hasFDerivAt.comp x hp
    have h₂ := ((h₁.sub_const z).const_smul t⁻¹).const_add z
    have hd : HasFDerivAt (dilate e z t)
        (t⁻¹ • ((fderiv ℝ e (P x)).comp (t • ContinuousLinearMap.id ℝ E3))) x := by
      have hfun : dilate e z t = fun y => z + t⁻¹ • (e (P y) - z) := by
        funext y
        simp only [dilate, if_neg ht, P]
      rw [hfun]
      exact h₂
    rw [hd.fderiv]
    intro v w hvw
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] at hvw
    exact (smul_right_injective E3 ht) (hder _ ((smul_right_injective E3 (inv_ne_zero ht)) hvw))

set_option maxHeartbeats 800000 in
private theorem ambient_path :
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f : S → E3), IsImmersion f → Function.Injective f →
    ∀ (e : E3 → E3) (z : E3), ContDiff ℝ ∞ e → Function.Injective e →
      (∀ x, Function.Injective (fderiv ℝ e x)) → e =ᶠ[𝓝 z] id →
    ∃ G : unitInterval → S → E3, G 0 = f ∧ G 1 = e ∘ f ∧
      (∀ t, ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (G t)) ∧
      (∀ t, Function.Injective (G t)) ∧ Continuous (fun p : unitInterval × S => G p.1 p.2) ∧
      ∀ (t : unitInterval) (x : S),
        let c := chartAt E2 x
        let h := fun (u : unitInterval) (y : E2) => G u (c.symm y)
        Function.Injective (fderiv ℝ (h t) (c x)) ∧
          ContinuousAt (fun p : unitInterval × E2 => fderiv ℝ (h p.1) p.2) (t, c x) := by
  intro S _ _ _ f hf hfinj e z he heinj heder hfixed
  let D := dilate e z
  have hD := dilate_smooth e z he hfixed
  have hDt (u : ℝ) : ContDiff ℝ ∞ (D u) :=
    hD.comp (contDiff_const.prodMk contDiff_id)
  let G (u : unitInterval) (x : S) := D (u : ℝ) (f x)
  have hzero : G 0 = f := by ext x; simp [G,D,dilate]
  have hone : G 1 = e ∘ f := by ext x; simp [G,D,dilate]
  refine ⟨G, hzero, hone, fun u => (hDt u).contMDiff.comp hf.1,
    fun u => (dilate_inj e z heinj u).comp hfinj, ?_, ?_⟩
  · exact hD.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hf.1.continuous.comp continuous_snd))
  intro t x
  let c := chartAt E2 x
  let k (y : E2) := f (c.symm y)
  let B (u : ℝ) (y : E2) := D u (k y)
  have hc : c x ∈ c.target := c.map_source (mem_chart_source E2 x)
  have hs : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hk : ContDiffAt ℝ ∞ k (c x) :=
    ((hf.1.contMDiffAt.comp _ (hs.contMDiffAt (c.open_target.mem_nhds hc))).contDiffAt)
  have hk' : fderiv ℝ k (c x) = mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x := by
    have hx : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x :=
      hf.1.contMDiffAt.mdifferentiableAt (by simp)
    simp [mfderiv, hx, k, c, mfld_simps, chartAt_self_eq, Function.comp_def]
  change Function.Injective (fderiv ℝ (B (t : ℝ)) (c x)) ∧
    ContinuousAt (fun p : unitInterval × E2 => fderiv ℝ (B (p.1 : ℝ)) p.2) (t, c x)
  constructor
  · have h₁ := ((hDt (t : ℝ)).differentiable (by simp) (k (c x))).hasFDerivAt
    have h₂ := (hk.differentiableAt (by simp)).hasFDerivAt
    change Function.Injective (fderiv ℝ ((D (t : ℝ)) ∘ k) (c x))
    rw [(h₁.comp _ h₂).fderiv]
    have hkInj : Function.Injective (fderiv ℝ k (c x)) := by
      rw [hk']
      exact hf.2 x
    exact (dilate_deriv_inj e z he heder (t : ℝ) _).comp hkInj
  · have hkSnd : ContDiffAt ℝ ∞ (fun p : (ℝ × E2) × E2 => k p.2)
        (((t : ℝ), c x), c x) :=
      ContDiffAt.comp (g := k) (f := Prod.snd) (((t : ℝ), c x), c x) hk contDiffAt_snd
    have hB : ContDiffAt ℝ ∞ (fun p : (ℝ × E2) × E2 => B p.1.1 p.2)
        (((t : ℝ), c x), c x) :=
      hD.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk hkSnd)
    have hd : ContDiffAt ℝ 0 (fun p : ℝ × E2 => fderiv ℝ (B p.1) p.2) ((t : ℝ), c x) :=
      ContDiffAt.fderiv (f := fun p : ℝ × E2 => B p.1) (g := Prod.snd) hB contDiffAt_snd (by simp)
    have htime : Continuous (fun p : unitInterval × E2 => ((p.1 : ℝ), p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact ContinuousAt.comp (f := fun p : unitInterval × E2 => ((p.1 : ℝ), p.2))
      (x := (t, c x)) hd.continuousAt htime.continuousAt

private theorem secant_deriv :
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S]
    (f g : S → E3),
    let chartDeriv (k : S → E3) (x : S) : E2 →L[ℝ] E3 :=
      mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) k x
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f →
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g →
    (∀ x y, ‖(g x - g y) - (f x - f y)‖ ≤ (1 / 2 : ℝ) * ‖f x - f y‖) →
    ∀ (x : S) (v : E2),
      ‖chartDeriv g x v -
        chartDeriv f x v‖ ≤
      (1 / 2 : ℝ) * ‖chartDeriv f x v‖ := by
  intro S _ _ f g
  dsimp only
  intro hf hg h x v
  let chartDeriv (k : S → E3) (x : S) : E2 →L[ℝ] E3 :=
    mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) k x
  change ‖chartDeriv g x v - chartDeriv f x v‖ ≤ (1 / 2 : ℝ) * ‖chartDeriv f x v‖
  let e := extChartAt (𝓘(ℝ, E2)) x
  let line : ℝ → E2 := fun t => e x + t • (v : E2)
  have hline : HasDerivAt line (v : E2) 0 := by
    simpa [line] using (hasDerivAt_id (0 : ℝ)).smul_const (v : E2) |>.const_add (e x)
  have chart_diff (k : S → E3)
      (hk : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ k) :
      HasFDerivAt (k ∘ e.symm) (chartDeriv k x) (line 0) := by
    have hwithin : HasFDerivWithinAt
        (writtenInExtChartAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) x k)
        (chartDeriv k x) (Set.range (𝓘(ℝ, E2))) (e x) :=
      (hk.mdifferentiable (by simp) x).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp] at hwithin
    simpa only [line, zero_smul, add_zero] using hwithin
  have hf'' := chart_diff f hf
  have hg'' := chart_diff g hg
  have hfd := hf''.comp_hasDerivAt 0 hline
  have hgd := hg''.comp_hasDerivAt 0 hline
  have hfl := hasDerivAt_iff_tendsto_slope.mp hfd
  have hgl := hasDerivAt_iff_tendsto_slope.mp hgd
  apply le_of_tendsto_of_tendsto (hgl.sub hfl).norm (hfl.norm.const_mul (1 / 2 : ℝ))
  filter_upwards with t
  simp only [slope_def_module, Function.comp_apply, ← smul_sub, norm_smul]
  have hq := mul_le_mul_of_nonneg_left (h (e.symm (line t)) (e.symm (line 0)))
    (norm_nonneg ((t - 0)⁻¹))
  simpa only [mul_left_comm, mul_assoc] using hq

private theorem reach_all {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {p : T → Prop} {a : T} (ha : p a) (h : ∀ t, ∀ᶠ u in 𝓝 t, p t ↔ p u) : ∀ t, p t := by
  let A : Set T := {t | p t}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht => (h t).mono fun _ hu => hu.mp ht
  have hc : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun _ hu hb => ht (hu.mpr hb)
  have hA : A = univ := (show IsClopen A from
    ⟨by simpa only [compl_compl] using hc.isClosed_compl, ho⟩).eq_univ ⟨a, ha⟩
  intro t
  have ht : t ∈ A := by rw [hA]; exact mem_univ t
  exact ht

private theorem near_good {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {f g : S → E3}
    (hf : IsImmersion f) (hfi : Function.Injective f)
    (hg : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g)
    (h : ∀ x y, ‖(g x - g y) - (f x - f y)‖ ≤ (1 / 2 : ℝ) * ‖f x - f y‖) :
    IsImmersion g ∧ Function.Injective g := by
  have zero {a b : E3} (hab : ‖b - a‖ ≤ (1 / 2 : ℝ) * ‖a‖) (hb : b = 0) : a = 0 := by
    rw [hb, zero_sub, norm_neg] at hab
    exact norm_le_zero_iff.mp (by linarith)
  refine ⟨⟨hg, fun x => ?_⟩, fun x y hxy => ?_⟩
  · let D (k : S → E3) : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) k x
    have hb (v : E2) : ‖D g v - D f v‖ ≤ (1 / 2 : ℝ) * ‖D f v‖ :=
      secant_deriv S f g hf.1 hg h x v
    have hfd : Function.Injective (D f) := hf.2 x
    change Function.Injective (D g)
    intro v w hvw
    have hz : D g (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hz' := zero (hb (v - w)) hz
    exact sub_eq_zero.mp (hfd (hz'.trans (map_zero (D f)).symm))
  · exact hfi (sub_eq_zero.mp (zero (h x y) (sub_eq_zero.mpr hxy)))

private theorem near_segment {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {f g : S → E3}
    (hf : IsImmersion f) (hfi : Function.Injective f)
    (hg : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g)
    (h : ∀ x y, ‖(g x - g y) - (f x - f y)‖ ≤ (1 / 2 : ℝ) * ‖f x - f y‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsImmersion (fun x => f x + t • (g x - f x)) ∧
      Function.Injective (fun x => f x + t • (g x - f x)) := by
  apply near_good hf hfi
  · have hc : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ (fun _ : S => t) := contMDiff_const
    exact hf.1.add (hc.smul (hg.sub hf.1))
  · intro x y
    have he : ((f x + t • (g x - f x)) - (f y + t • (g y - f y))) - (f x - f y) =
        t • ((g x - g y) - (f x - f y)) := by module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h x y)

private theorem ambient_reach (S : Type) [TopologicalSpace S] [CompactSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] (f : S → E3) (hf : IsImmersion f) (hfi : Function.Injective f)
    (e : E3 → E3) (z : E3) (he : ContDiff ℝ ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (fderiv ℝ e x)) (hez : e =ᶠ[𝓝 z] id) :
    Relation.ReflTransGen (fun f g : S → E3 => ∀ t ∈ Icc (0 : ℝ) 1,
      IsImmersion (fun x => f x + t • (g x - f x)) ∧
        Function.Injective (fun x => f x + t • (g x - f x))) f (e ∘ f) := by
  obtain ⟨G, G0, G1, smooth, inj, cont, ctl⟩ := ambient_path S f hf hfi e z he hei hed hez
  have near : ∀ t, ∀ᶠ u in 𝓝 t, ∀ x y,
      ‖(G u x - G u y) - (G t x - G t y)‖ ≤ (1 / 2 : ℝ) * ‖G t x - G t y‖ := by
    intro t
    apply uniform_secants S G t cont (inj t)
    intro x
    let c := chartAt E2 x
    let g (u : unitInterval) (z : E2) := G u (c.symm z)
    have hx : x ∈ c.source := mem_chart_source E2 x
    have hdiff : ∀ᶠ p : unitInterval × E2 in 𝓝 (t, c x), DifferentiableAt ℝ (g p.1) p.2 := by
      have htarget : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds (c.map_source hx)
      filter_upwards [prod_mem_nhds (univ_mem : (univ : Set unitInterval) ∈ 𝓝 t) htarget]
        with p hp
      have hs : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target := contMDiffOn_chart_symm
      have hc := hs.contMDiffAt (c.open_target.mem_nhds hp.2)
      exact (((smooth p.1).contMDiffAt.comp p.2 hc).contDiffAt).differentiableAt (by simp)
    obtain ⟨hA, hd⟩ := ctl t x
    obtain ⟨r, hr, hball⟩ := local_secants g t (c x) hdiff hd hA
    refine ⟨c.source ∩ c ⁻¹' ball (c x) r,
      (c.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, mem_ball_self hr⟩, ?_⟩
    filter_upwards [hball] with u hu a ha b hb
    have h := hu (c a) ha.2 (c b) hb.2
    simpa only [g, c.left_inv ha.1, c.left_inv hb.1] using h
  let edge (f g : S → E3) : Prop := ∀ t ∈ Icc (0 : ℝ) 1,
      IsImmersion (fun x => f x + t • (g x - f x)) ∧
        Function.Injective (fun x => f x + t • (g x - f x))
  have back {f g : S → E3} (h : edge f g) : edge g f := by
    intro t ht
    have h' := h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hq : (fun x => f x + (1 - t) • (g x - f x)) = fun x => g x + t • (f x - g x) := by
      funext x
      module
    rwa [hq] at h'
  change Relation.ReflTransGen edge f (e ∘ f)
  have immA : ∀ t, IsImmersion (G t) := by
    have hs : ∀ t, ∀ᶠ u in 𝓝 t, IsImmersion (G t) ↔ IsImmersion (G u) := by
      intro t
      filter_upwards [near t] with u hu
      refine ⟨fun h => (near_good h (inj t) (smooth u) hu).1, fun h => ⟨smooth t, fun x => ?_⟩⟩
      let D (k : S → E3) : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) k x
      have hb (v : E2) : ‖D (G u) v - D (G t) v‖ ≤ (1 / 2 : ℝ) * ‖D (G t) v‖ :=
        secant_deriv S (G t) (G u) (smooth t) (smooth u) hu x v
      have hu' : Function.Injective (D (G u)) := h.2 x
      change Function.Injective (D (G t))
      intro v w hvw
      have hz : D (G t) (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have h1 := hb (v - w)
      rw [hz, sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at h1
      exact sub_eq_zero.mp (hu' (h1.trans (map_zero (D (G u))).symm))
    exact reach_all (a := (0 : unitInterval)) (by rw [G0]; exact hf) hs
  have reached : ∀ t, Relation.ReflTransGen edge f (G t) := by
    refine reach_all (a := (0 : unitInterval)) (by rw [G0]) ?_
    intro t
    filter_upwards [near t] with u hu
    have hedge : edge (G t) (G u) := fun s hs => near_segment (immA t) (inj t) (smooth u) hu hs
    exact ⟨fun h => h.tail hedge, fun h => h.tail (back hedge)⟩
  rw [← G1]
  exact reached 1

end Ambient

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro normals rings indicable rigid S _ _ _ _ _ _ _ F safe inj₀ inj₁ single
  have imm₀ := safe.2.1 0 (by simp)
  have imm₁ := safe.2.1 1 (by simp)
  have h₀ : Continuous (F 0) := imm₀.1.continuous
  have h₁ : Continuous (F 1) := imm₁.1.continuous
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨ν, hν, hunit, hout⟩ := normals S F safe inj₀ inj₁ single
  obtain ⟨e, z, heq, he, hei, hed, hez⟩ := rigid S F ν safe.1 safe.2.1 inj₀ inj₁ hν hunit
    (by simpa only [true_iff] using hout) s h₀ h₁ (fun b => by
      obtain ⟨Ψ, hΨ⟩ := rings S F safe inj₀ inj₁ single b s h₀ h₁
      obtain ⟨φ, hφ⟩ := group_iso_of_ring_iso (indicable S (F 0) imm₀ inj₀ b _)
        (indicable S (F 1) imm₁ inj₁ b _) Ψ
      exact ⟨φ, fun γ => hφ _ _ (hΨ γ)⟩)
  rw [← heq]
  exact ambient_reach S (F 0) imm₀ inj₀ e z he hei hed hez

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
