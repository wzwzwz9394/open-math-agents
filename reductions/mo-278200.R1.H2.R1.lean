import OMAReductions.R_mo_278200_R1

-- Reduction mo-278200.R1.H2.R1 of step mo-278200.R1.H2
-- Credit: @qixingyiguan

/-!
The exponent detects orders missing from the divisors of a proposed bound.
Only when two maximal orders already have lcm equal to the exponent do we
need to mix orders. In that case we ask for a commuting pair, one element
escaping each power identity, with relatively prime orders.
-/
namespace OMA.R_mo_278200_R1_H2_R1

open OMA.S_mo_278200

/-- Non-realization of the exponent as the order of a single element. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    (∃ a b : G, a * b ≠ b * a) → ∀ g : G, orderOf g ≠ Monoid.exponent G

/-- A local commuting-pair question only for pairs realizing the exponent by lcm. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    (∃ a b : G, a * b ≠ b * a) →
    ∀ m ∈ mu G, ∀ n ∈ mu G, m ≠ n → Nat.lcm m n = Monoid.exponent G →
      ∃ x y : G, Commute x y ∧ Nat.Coprime (orderOf x) (orderOf y) ∧
        x ^ m ≠ 1 ∧ y ^ n ≠ 1

/-- Maximize the order among elements whose orders are multiples of a fixed one. -/
private theorem maximal_multiple (G : Type) [Group G] [Finite G] (x : G) :
    ∃ m ∈ mu G, orderOf x ∣ m := by
  let s : Set G := {y | orderOf x ∣ orderOf y}
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image s orderOf (Set.toFinite s) ⟨x, dvd_refl _⟩
  refine ⟨orderOf y, ⟨⟨y, rfl⟩, ?_⟩, hy⟩
  rintro _ ⟨z, rfl⟩ h
  exact Nat.le_antisymm (hmax z (dvd_trans hy h)) (Nat.le_of_dvd (orderOf_pos z) h)

private theorem escape_order (G : Type) [Group G] [Finite G] (d : ℕ)
    (h : ¬ Monoid.exponent G ∣ d) : ∃ m ∈ mu G, ¬ m ∣ d := by
  rw [Monoid.exponent_dvd, not_forall] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, hm, hxm⟩ := maximal_multiple G x
  exact ⟨m, hm, fun hmd => hx (dvd_trans hxm hmd)⟩

private theorem divides_exp {G : Type} [Group G] {m : ℕ} (hm : m ∈ mu G) :
    m ∣ Monoid.exponent G := by
  obtain ⟨g, rfl⟩ := hm.1
  exact Monoid.order_dvd_exponent g

theorem main : H1 → H2 → OMA.R_mo_278200_R1.H2 := by
  intro h₁ h₂ G _ _ hs hna hfin _ hex
  obtain ⟨m, hm, _⟩ := hex
  have hmiss : ¬ Monoid.exponent G ∣ m := by
    intro h
    obtain ⟨g, hg⟩ := hm.1
    exact h₁ G hs hna g (hg.trans (Nat.dvd_antisymm (divides_exp hm) h))
  obtain ⟨n, hn, hnm⟩ := escape_order G m hmiss
  have hne : m ≠ n := fun e => hnm (dvd_of_eq e.symm)
  have third : ∃ k ∈ mu G, (¬ k ∣ m) ∧ (¬ k ∣ n) := by
    by_cases h : Monoid.exponent G ∣ Nat.lcm m n
    · have he := Nat.dvd_antisymm (Nat.lcm_dvd (divides_exp hm) (divides_exp hn)) h
      obtain ⟨x, y, hxy, hcop, hx, hy⟩ := h₂ G hs hna m hm n hn hne he
      obtain ⟨k, hk, hd⟩ := maximal_multiple G (x * y)
      rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime hcop] at hd
      have hxl : orderOf x ∣ k := dvd_trans (dvd_mul_right _ _) hd
      have hyl : orderOf y ∣ k := dvd_trans (dvd_mul_left _ _) hd
      exact ⟨k, hk, fun hkm => hx (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans hxl hkm)),
        fun hkn => hy (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans hyl hkn))⟩
    · obtain ⟨k, hk, hkl⟩ := escape_order G (Nat.lcm m n) h
      exact ⟨k, hk, fun hkm => hkl (dvd_trans hkm (Nat.dvd_lcm_left _ _)),
        fun hkn => hkl (dvd_trans hkn (Nat.dvd_lcm_right _ _))⟩
  obtain ⟨k, hk, hkm, hkn⟩ := third
  have hout : k ∉ ({m, n} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h => h.elim (fun e => hkm (dvd_of_eq e)) (fun e => hkn (dvd_of_eq e))
  have hsub : ({k, m, n} : Set ℕ) ⊆ mu G :=
    Set.insert_subset hk (Set.insert_subset hm (Set.singleton_subset_iff.mpr hn))
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_insert_of_notMem hout, Set.ncard_pair hne] at hcard
  exact hcard

end OMA.R_mo_278200_R1_H2_R1

