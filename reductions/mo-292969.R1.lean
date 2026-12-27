import OMAStatements.S_mo_292969

-- Reduction mo-292969.R1 of 2-generator subgroups of an Artin group of small type
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_292969_R1

open OMA.S_mo_292969

private theorem has_exponent_sum {ι : Type} (A : SimpleGraph ι) :
    ∃ σ : ArtinGroup A →* Multiplicative ℤ,
      ∀ i, σ (generator A i) = Multiplicative.ofAdd 1 := by
  have rels : ∀ r ∈ relators A,
      FreeGroup.lift (fun _ : ι => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
    rintro r ⟨i, j, _, h | h⟩ <;> rcases h with ⟨_, rfl⟩ <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup rels, fun i => PresentedGroup.toGroup.of rels⟩

private theorem zpow_exponent {G : Type} [Group G] {σ : G →* Multiplicative ℤ}
    {a : G} (ha : σ a = Multiplicative.ofAdd 1) (m : ℤ) : σ (a ^ m) = Multiplicative.ofAdd m := by
  rw [map_zpow, ha, ← ofAdd_zsmul]
  simp [zsmul_eq_mul]

private theorem cyclic_closure {G : Type} [Group G] {σ : G →* Multiplicative ℤ}
    {a : G} (ha : σ a = Multiplicative.ofAdd 1) :
    Nonempty (Subgroup.closure ({a} : Set G) ≃* Multiplicative ℤ) := by
  have injective : Function.Injective (zpowersHom G a) := by
    apply (injective_iff_map_eq_one _).2
    intro u hu
    change a ^ u.toAdd = 1 at hu
    have h := zpow_exponent ha u.toAdd
    rw [hu, map_one] at h
    exact h.symm
  have range_eq : (zpowersHom G a).range = Subgroup.closure ({a} : Set G) :=
    (Subgroup.range_zpowersHom a).trans (Subgroup.zpowers_eq_closure a)
  rw [← range_eq]
  exact ⟨(MonoidHom.ofInjective injective).symm⟩

private theorem commuting_closure {G : Type} [Group G] {σ : G →* Multiplicative ℤ}
    {a b : G} (ha : σ a = Multiplicative.ofAdd 1) (hb : σ b = Multiplicative.ofAdd 1)
    (hc : Commute a b) (difference : ∀ m : ℤ, (a * b⁻¹) ^ m = 1 → m = 0) :
    Nonempty (Subgroup.closure ({a, b} : Set G) ≃* (Multiplicative ℤ × Multiplicative ℤ)) := by
  have commute_powers : ∀ m n : Multiplicative ℤ, Commute (zpowersHom G a m) (zpowersHom G b n) := by
    intro m n
    exact hc.zpow_zpow m.toAdd n.toAdd
  let φ := (zpowersHom G a).noncommCoprod (zpowersHom G b) commute_powers
  have injective : Function.Injective φ := by
    apply (injective_iff_map_eq_one _).2
    rintro ⟨u, v⟩ huv
    change a ^ u.toAdd * b ^ v.toAdd = 1 at huv
    have sum_zero : u.toAdd + v.toAdd = 0 := by
      have h := congrArg (fun w => (σ w).toAdd) huv
      rw [map_mul, zpow_exponent ha, zpow_exponent hb, map_one] at h
      exact h
    have hv : v.toAdd = -u.toAdd := by omega
    have hu : u.toAdd = 0 := difference _ (by
      rw [hc.inv_right.mul_zpow, inv_zpow]
      simpa only [hv, zpow_neg] using huv)
    have hv_zero : v.toAdd = 0 := by omega
    exact Prod.ext hu hv_zero
  have range_eq : φ.range = Subgroup.closure ({a, b} : Set G) := by
    calc
      φ.range = (zpowersHom G a).range ⊔ (zpowersHom G b).range :=
        MonoidHom.noncommCoprod_range _ _ commute_powers
      _ = Subgroup.closure ({a, b} : Set G) := by
        rw [Subgroup.range_zpowersHom, Subgroup.range_zpowersHom, Subgroup.zpowers_eq_closure,
          Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
        simp [Set.pair_comm]
  rw [← range_eq]
  exact ⟨(MonoidHom.ofInjective injective).symm⟩

private theorem range_two {G : Type} (a b : G) :
    Set.range (fun i : Fin 2 => if i = 0 then a else b) = {a, b} := by
  ext z
  simp [Fin.exists_fin_two, eq_comm]

private theorem has_braid_map {G : Type} [Group G] {a b : G} (braid : a * b * a = b * a * b) :
    ∃ φ : ThreeStrandBraid →* G,
      φ (generator (⊤ : SimpleGraph (Fin 2)) 0) = a ∧
      φ (generator (⊤ : SimpleGraph (Fin 2)) 1) = b := by
  let f : Fin 2 → G := fun i => if i = 0 then a else b
  have rels : ∀ r ∈ relators (⊤ : SimpleGraph (Fin 2)), FreeGroup.lift f r = 1 := by
    rintro r ⟨i, j, hij, h | h⟩
    · rcases h with ⟨_, rfl⟩
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [f] using braid
      · simpa [f] using braid.symm
      · exact (hij rfl).elim
    · exact (h.1 ((SimpleGraph.top_adj _ _).2 hij)).elim
  exact ⟨PresentedGroup.toGroup rels, by simp [generator, f], by simp [generator, f]⟩

private theorem braid_range {G : Type} [Group G] {a b : G} {φ : ThreeStrandBraid →* G}
    (ha : φ (generator (⊤ : SimpleGraph (Fin 2)) 0) = a)
    (hb : φ (generator (⊤ : SimpleGraph (Fin 2)) 1) = b) :
    φ.range = Subgroup.closure ({a, b} : Set G) := by
  rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of (relators ⊤),
    MonoidHom.map_closure, ← Set.range_comp]
  have hf : (fun i : Fin 2 => φ (PresentedGroup.of i)) = (fun i => if i = 0 then a else b) := by
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [generator] using ha, by simpa [generator] using hb⟩)
  change Subgroup.closure (Set.range (fun i : Fin 2 => φ (PresentedGroup.of i))) = _
  rw [hf, range_two]

/-- Distinct commuting conjugates have a difference of infinite order. -/
def H1 : Prop :=
  ∀ (ι : Type) (A : SimpleGraph ι) (i j : ι) (x y : ArtinGroup A),
    let a := x * generator A i * x⁻¹
    let b := y * generator A j * y⁻¹
    a ≠ b → Commute a b → ∀ m : ℤ, (a * b⁻¹) ^ m = 1 → m = 0

/-- The presentation map for a noncommuting braided pair is faithful. -/
def H2 : Prop :=
  ∀ (ι : Type) (A : SimpleGraph ι) (i j : ι) (x y : ArtinGroup A),
    let a := x * generator A i * x⁻¹
    let b := y * generator A j * y⁻¹
    ¬ Commute a b → a * b * a = b * a * b →
    ∀ φ : ThreeStrandBraid →* ArtinGroup A,
      φ (generator (⊤ : SimpleGraph (Fin 2)) 0) = a →
      φ (generator (⊤ : SimpleGraph (Fin 2)) 1) = b → Function.Injective φ

/-- Pairs with neither a commutation nor a braid relation freely generate. -/
def H3 : Prop :=
  ∀ (ι : Type) (A : SimpleGraph ι) (i j : ι) (x y : ArtinGroup A),
    let a := x * generator A i * x⁻¹
    let b := y * generator A j * y⁻¹
    ¬ Commute a b → a * b * a ≠ b * a * b →
    Function.Injective (FreeGroup.lift (fun k : Fin 2 => if k = 0 then a else b))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_292969.main := by
  intro h1 h2 h3 ι A i j x y
  dsimp only
  let a := x * generator A i * x⁻¹
  let b := y * generator A j * y⁻¹
  change (a = b ∧ Nonempty (Subgroup.closure ({a, b} : Set _) ≃* Multiplicative ℤ)) ∨ _
  obtain ⟨σ, hσ⟩ := has_exponent_sum A
  have ha : σ a = Multiplicative.ofAdd 1 := by simp [a, hσ]
  have hb : σ b = Multiplicative.ofAdd 1 := by simp [b, hσ]
  by_cases eq : a = b
  · refine Or.inl ⟨eq, ?_⟩
    rw [← eq, Set.pair_eq_singleton]
    exact cyclic_closure ha
  by_cases commute : Commute a b
  · exact Or.inr (Or.inl (commuting_closure ha hb commute (h1 ι A i j x y eq commute)))
  by_cases braid : a * b * a = b * a * b
  · obtain ⟨φ, hφa, hφb⟩ := has_braid_map braid
    refine Or.inr (Or.inr (Or.inl ?_))
    change Nonempty (Subgroup.closure ({a, b} : Set _) ≃* ThreeStrandBraid)
    rw [← braid_range hφa hφb]
    exact ⟨(MonoidHom.ofInjective (h2 ι A i j x y commute braid φ hφa hφb)).symm⟩
  · refine Or.inr (Or.inr (Or.inr ?_))
    change Nonempty (Subgroup.closure ({a, b} : Set _) ≃* FreeGroup (Fin 2))
    rw [← range_two a b, ← FreeGroup.range_lift_eq_closure]
    exact ⟨(MonoidHom.ofInjective (h3 ι A i j x y commute braid)).symm⟩

end OMA.R_mo_292969_R1
