import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups

/-!
# Polynomial diameter of the alternating groups: four steps

Credit: @GusEllerm

The steps follow the Lean proof of Babai's conjecture for alternating groups by Matija Bucić
(https://github.com/mbucic4/polynomial-diameter-palomar, Apache-2.0).
-/

open scoped Pointwise
open Equiv Finset Real

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3

/-- One scale: a symmetric generating set of `A_n` covers `A_n` at a polynomial radius, or its
polynomial ball has logarithmic size at least `H log² n`. -/
def H1 : Prop :=
  ∀ H : ℝ, ∃ b d : ℕ, ∀ n : ℕ, d ≤ n → ∀ S : Finset (Perm (Fin n)), (∀ g ∈ S, g⁻¹ ∈ S) →
    Subgroup.closure (S : Set (Perm (Fin n))) = alternatingGroup (Fin n) →
    (∀ g ∈ alternatingGroup (Fin n), g ∈ (insert 1 S) ^ n ^ b) ∨
      H * log n ^ 2 ≤ log #((insert 1 S) ^ n ^ b)

/-- First accurate law: a symmetric, 9-transitive `S` whose ball has logarithmic size at least
`H log² n` has, after a polynomial factor in the radius, a short word moving at most 51% of the
points, or a symmetric weight on words that is nearly uniform on tuples of length `⌈10¹⁹ log n⌉`. -/
def H2 : Prop :=
  ∃ H : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (R : ℕ),
    let n := Fintype.card V
    let m := ⌈10 ^ 19 * log n⌉₊
    H ≤ n → 1 ≤ R → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    H * log n ^ 2 ≤ log #((insert 1 S) ^ R) →
    ∃ W, R ≤ W ∧ W ≤ R * n ^ H ∧
      ((∃ g ∈ (insert 1 S) ^ W, g ≠ 1 ∧ 100 * #g.support ≤ 51 * n) ∨
      ∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ W)) ∧
        ∑ g, w g = 1 ∧ ∀ x : Fin m ↪ V, ∑ y : Fin m ↪ V,
          |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin m ↪ V)| ≤
            2 * exp (-10 * m))

/-- Growth from the first accurate law to the last range: the statements of steps 2 and 4 (written
out again) give covering from logarithmic ball size `H log² n` on. -/
def H3 : Prop :=
  (∃ H : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (R : ℕ),
    let n := Fintype.card V
    let m := ⌈10 ^ 19 * log n⌉₊
    H ≤ n → 1 ≤ R → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    H * log n ^ 2 ≤ log #((insert 1 S) ^ R) →
    ∃ W, R ≤ W ∧ W ≤ R * n ^ H ∧
      ((∃ g ∈ (insert 1 S) ^ W, g ≠ 1 ∧ 100 * #g.support ≤ 51 * n) ∨
      ∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ W)) ∧
        ∑ g, w g = 1 ∧ ∀ x : Fin m ↪ V, ∑ y : Fin m ↪ V,
          |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin m ↪ V)| ≤
            2 * exp (-10 * m))) →
  (∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U : ℕ),
    let n := Fintype.card V
    let m := ⌈log n ^ 4⌉₊
    C ≤ n → 1 ≤ U → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    4 * m * log n ≤ log #((insert 1 S) ^ U) →
    (∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ U)) ∧
        ∑ g, w g = 1 ∧ ∀ x : Fin m ↪ V, ∑ y : Fin m ↪ V,
          |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin m ↪ V)| ≤
            2 * exp (-10 * m)) →
    ∀ g ∈ alternatingGroup V, g ∈ (insert 1 S) ^ (U * n ^ C)) →
  ∃ H : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (R : ℕ),
    H ≤ Fintype.card V → 1 ≤ R → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    H * log (Fintype.card V) ^ 2 ≤ log #((insert 1 S) ^ R) →
    ∀ g ∈ alternatingGroup V, g ∈ (insert 1 S) ^ (R * Fintype.card V ^ H)

/-- Last range: a symmetric, 9-transitive `S` with an accurate weight on tuples of length
`⌈log⁴ n⌉` and a ball of logarithmic size at least `4 ⌈log⁴ n⌉ log n` covers the alternating group
after a polynomial factor in the radius. -/
def H4 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U : ℕ),
    let n := Fintype.card V
    let m := ⌈log n ^ 4⌉₊
    C ≤ n → 1 ≤ U → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    4 * m * log n ≤ log #((insert 1 S) ^ U) →
    (∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ U)) ∧
        ∑ g, w g = 1 ∧ ∀ x : Fin m ↪ V, ∑ y : Fin m ↪ V,
          |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin m ↪ V)| ≤
            2 * exp (-10 * m)) →
    ∀ g ∈ alternatingGroup V, g ∈ (insert 1 S) ^ (U * n ^ C)

lemma dist_le_of_mem {n : ℕ} {S : Set (alternatingGroup (Fin n))} {T : Finset (Perm (Fin n))}
    (hT : ∀ g ∈ T, ∃ s ∈ S, (s : Perm (Fin n)) = g ∨ (s : Perm (Fin n)) = g⁻¹) (L : ℕ) :
    ∀ u v : alternatingGroup (Fin n), ((u⁻¹ * v : alternatingGroup (Fin n)) : Perm (Fin n)) ∈
      (insert 1 T) ^ L → ∃ p : (BabaiSeressConjectures.cayleyGraph S).Walk u v, p.length ≤ L := by
  induction L with
  | zero =>
    intro u v h
    rw [pow_zero, Finset.mem_one] at h
    have h1 : u⁻¹ * v = 1 := Subtype.ext h
    obtain rfl : u = v := inv_mul_eq_one.mp h1
    exact ⟨.nil, le_rfl⟩
  | succ L ih =>
    intro u v h
    rw [pow_succ', Finset.mem_mul] at h
    obtain ⟨a, ha, b, hb, hab⟩ := h
    rcases Finset.mem_insert.mp ha with rfl | ha
    · obtain ⟨p, hp⟩ := ih u v (by rwa [← hab, one_mul])
      exact ⟨p, by omega⟩
    · obtain ⟨s, hs, hsa⟩ := hT a ha
      have key : ∃ t : alternatingGroup (Fin n), (t : Perm (Fin n)) = a ∧ (t ∈ S ∨ t⁻¹ ∈ S) := by
        rcases hsa with h | h
        · exact ⟨s, h, .inl hs⟩
        · exact ⟨s⁻¹, by rw [Subgroup.coe_inv, h, inv_inv], .inr (by rwa [inv_inv])⟩
      obtain ⟨t, rfl, ht⟩ := key
      have hv : (((u * t)⁻¹ * v : alternatingGroup (Fin n)) : Perm (Fin n)) = b := by
        have h2 : (u * t)⁻¹ * v = t⁻¹ * (u⁻¹ * v) := by group
        rw [h2, Subgroup.coe_mul, ← hab, Subgroup.coe_inv, inv_mul_cancel_left]
      obtain ⟨p, hp⟩ := ih (u * t) v (by rwa [hv])
      by_cases h1 : t = 1
      · subst h1
        exact ⟨p.copy (mul_one u) rfl, by rw [SimpleGraph.Walk.length_copy]; omega⟩
      · have hadj : (BabaiSeressConjectures.cayleyGraph S).Adj u (u * t) := by
          simp only [BabaiSeressConjectures.cayleyGraph, SimpleGraph.fromRel_adj]
          refine ⟨fun h => h1 (left_eq_mul.mp h), ?_⟩
          rwa [inv_mul_cancel_left, mul_inv_rev, inv_mul_cancel_right]
        exact ⟨.cons hadj p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

lemma groupDiam_le {G : Type*} [Group G] [Fintype G] {B : ℕ}
    (h : ∀ S : Set G, Subgroup.closure S = ⊤ →
      ∀ u v : G, (BabaiSeressConjectures.cayleyGraph S).dist u v ≤ B) :
    BabaiSeressConjectures.groupDiam G ≤ B := by
  unfold BabaiSeressConjectures.groupDiam
  refine csSup_le ⟨_, Set.univ, Subgroup.closure_univ, rfl⟩ ?_
  rintro d ⟨S, hS, rfl⟩
  obtain ⟨u, v, huv⟩ := (BabaiSeressConjectures.cayleyGraph S).exists_dist_eq_diam
  exact huv ▸ h S hS u v

lemma groupDiam_le_card (G : Type*) [Group G] [Fintype G] :
    BabaiSeressConjectures.groupDiam G ≤ Fintype.card G := by
  refine groupDiam_le fun S _ u v => ?_
  by_cases h : (BabaiSeressConjectures.cayleyGraph S).Reachable u v
  · obtain ⟨p, hp, hl⟩ := h.exists_path_of_dist
    exact hl ▸ hp.length_lt.le
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable h]
    exact Nat.zero_le _

lemma nine {n : ℕ} (hn : 11 ≤ n) (p q : Fin 9 ↪ Fin n) :
    ∃ g ∈ alternatingGroup (Fin n), ∀ i, g (p i) = q i := by
  have h1 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) (n - 2) := by
    simpa using alternatingGroup.isMultiplyPretransitive (Fin n)
  have h2 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) 9 :=
    MulAction.isMultiplyPretransitive_of_le (n := n - 2) (by omega) (by simp)
  obtain ⟨g, hg⟩ := h2.exists_smul_eq p q
  exact ⟨g, g.2, fun i => DFunLike.congr_fun hg i⟩

/-- The four steps give the polynomial bound: steps 2 to 4 give covering from logarithmic ball
size `H log² n`, step 1 reaches that size, and small degrees are bounded by the group order. -/
theorem main : H1 → H2 → H3 → H4 →
    type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating := by
  classical
  intro h1 h2 h3 h4
  obtain ⟨H, hH⟩ := h3 h2 h4
  obtain ⟨b, d, hb⟩ := h1 H
  refine ⟨b + H + (d + H + 11), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [BabaiSeressConjectures.groupDiam_fin_one, Nat.cast_zero]
    positivity
  suffices h : BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n)) ≤
      n ^ (b + H + (d + H + 11)) by exact_mod_cast h
  by_cases hs : n < d + H + 11
  · calc BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n))
        ≤ Fintype.card (alternatingGroup (Fin n)) := groupDiam_le_card _
      _ ≤ Fintype.card (Perm (Fin n)) := Fintype.card_subtype_le _
      _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ _ := Nat.pow_le_pow_right hn (by omega)
  · refine groupDiam_le fun S hS u v => ?_
    let T : Finset (Perm (Fin n)) :=
      {g | ∃ s ∈ S, (s : Perm (Fin n)) = g ∨ (s : Perm (Fin n)) = g⁻¹}
    have hT : ∀ g ∈ T, ∃ s ∈ S, (s : Perm (Fin n)) = g ∨ (s : Perm (Fin n)) = g⁻¹ :=
      fun g hg => (Finset.mem_filter.mp hg).2
    have hinv : ∀ g ∈ T, g⁻¹ ∈ T := fun g hg => by
      obtain ⟨s, hs, h⟩ := hT g hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, by rw [inv_inv]; exact h.symm⟩
    have hcl : Subgroup.closure (T : Set (Perm (Fin n))) = alternatingGroup (Fin n) := by
      apply le_antisymm
      · refine (Subgroup.closure_le _).mpr fun g hg => ?_
        obtain ⟨s, -, h | h⟩ := hT g hg
        · exact h ▸ s.2
        · exact inv_mem_iff.mp (h ▸ s.2)
      · have h5 := congrArg (Subgroup.map (alternatingGroup (Fin n)).subtype) hS
        rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h5
        rw [← h5]
        refine Subgroup.closure_mono ?_
        rintro _ ⟨s, hs, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, .inl rfl⟩)
    have hcov : ∀ g ∈ alternatingGroup (Fin n), g ∈ (insert 1 T) ^ n ^ (b + H) := by
      rcases hb n (by omega) T hinv hcl with h | h
      · exact fun g hg => Finset.pow_subset_pow_right (Finset.mem_insert_self 1 T)
          (Nat.pow_le_pow_right hn (Nat.le_add_right b H)) (h g hg)
      · have h6 := hH (Fin n) T (n ^ b) (by rw [Fintype.card_fin]; omega) (Nat.one_le_pow _ _ hn)
          hinv (fun p q => by rw [hcl]; exact nine (by omega) p q)
          (by rw [Fintype.card_fin]; exact h)
        rwa [Fintype.card_fin, ← pow_add] at h6
    obtain ⟨p, hp⟩ := dist_le_of_mem hT _ u v (hcov _ (u⁻¹ * v).2)
    exact (SimpleGraph.dist_le p).trans (hp.trans (Nat.pow_le_pow_right hn (Nat.le_add_right _ _)))

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3
