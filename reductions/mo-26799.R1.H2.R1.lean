import OMAReductions.R_mo_26799_R1

-- Reduction mo-26799.R1.H2.R1 of step mo-26799.R1.H2
-- Credit: @qixingyiguan

/-!
Normalize by the two roots of the last quadratic derivative, translating
their midpoint to zero and scaling their distance to one. No ordering or
continuous choice of those roots is needed. Each original point lies in a
connected affine family meeting the slice. The two remaining tasks separate
the topology of this smaller slice from the algebra of changing coordinates.
-/

namespace OMA.R_mo_26799_R1_H2_R1

open OMA.S_mo_26799 Set Polynomial

/-- The normalized locus has three real constraints on the last quadratic. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → IsConnected {a : Fin n → ℂ |
    (∀ k : ℕ, k + 2 ≤ n →
      rootsInStrictConvexPosition ((derivative^[k]) (monicPolynomial n a)) (n-k)) ∧
    ∃ x y : ℂ, ((derivative^[n-2]) (monicPolynomial n a)).eval x = 0 ∧
      ((derivative^[n-2]) (monicPolynomial n a)).eval y = 0 ∧
      x + y = 0 ∧ ‖x - y‖ = 1}

/-- Covariance for the binomial expansion of s^n p(X/s + t).
Only the quadratic derivative needs an explicit transport of individual roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a : Fin n → ℂ,
    (∀ k : ℕ, k + 2 ≤ n →
      rootsInStrictConvexPosition ((derivative^[k]) (monicPolynomial n a)) (n-k)) →
    ∀ s t : ℂ, s ≠ 0 →
    let b := fun i : Fin n => s^(n-i.val) * (a i + (n.choose i.val : ℂ) * t^(n-i.val) +
      ∑ j ∈ (Finset.univ.filter fun j : Fin n => i.val < j.val),
        a j * (j.val.choose i.val : ℂ) * t^(j.val-i.val))
    (∀ k : ℕ, k + 2 ≤ n →
      rootsInStrictConvexPosition ((derivative^[k]) (monicPolynomial n b)) (n-k)) ∧
    ∀ z : ℂ, ((derivative^[n-2]) (monicPolynomial n a)).eval z = 0 →
      ((derivative^[n-2]) (monicPolynomial n b)).eval (s * (z-t)) = 0

/-- A connected spine together with arbitrary intersecting connected pieces. -/
lemma attach {X : Type} [TopologicalSpace X] {A B : Set X}
    (sub : B ⊆ A) (conn : IsConnected B)
    (piece : ∀ x ∈ A, ∃ T ⊆ A, x ∈ T ∧ IsConnected T ∧ (B ∩ T).Nonempty) :
    IsConnected A := by
  obtain ⟨b, hb⟩ := conn.nonempty
  refine ⟨⟨b, sub hb⟩, isPreconnected_of_forall b ?_⟩
  intro x hx
  obtain ⟨T, hT, xt, ct, meet⟩ := piece x hx
  exact ⟨B ∪ T, union_subset sub hT, Or.inl hb, Or.inr xt,
    (IsConnected.union meet conn ct).isPreconnected⟩

theorem main : H1 → H2 → OMA.R_mo_26799_R1.H2 := by
  intro slice cov n hn
  let A : Set (Fin n → ℂ) := {a | ∀ k : ℕ, k + 2 ≤ n →
    rootsInStrictConvexPosition ((derivative^[k]) (monicPolynomial n a)) (n-k)}
  change IsConnected A
  refine attach (A := A) (fun _ ha => ha.1) (slice n hn) ?_
  intro a ha
  let F (p : ℂ × ℂ) (i : Fin n) := p.1^(n-i.val) *
    (a i + (n.choose i.val : ℂ) * p.2^(n-i.val) +
      ∑ j ∈ (Finset.univ.filter fun j : Fin n => i.val < j.val),
        a j * (j.val.choose i.val : ℂ) * p.2^(j.val-i.val))
  let D := (({0} : Set ℂ)ᶜ) ×ˢ (univ : Set ℂ)
  have cd : IsConnected D :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).prod isConnected_univ
  have cf : Continuous F := by
    apply continuous_pi
    intro i
    simp only [F]
    fun_prop
  refine ⟨F '' D, ?_, ?_, cd.image F cf.continuousOn, ?_⟩
  · rintro _ ⟨⟨s,t⟩, hp, rfl⟩
    exact (cov n hn a ha s t hp.1).1
  · refine ⟨(1,0), ⟨one_ne_zero, mem_univ _⟩, ?_⟩
    funext i
    have vanish : (∑ j ∈ (Finset.univ.filter fun j : Fin n => i.val < j.val),
        a j * (j.val.choose i.val : ℂ) * (0 : ℂ)^(j.val-i.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have lt := (Finset.mem_filter.mp hj).2
      rw [zero_pow (by omega : j.val-i.val ≠ 0), mul_zero]
    simp only [F, one_pow, vanish, zero_pow (by omega : n-i.val ≠ 0),
      mul_zero, add_zero, one_mul]
  · have quad := ha (n-2) (by omega)
    have size : {z : ℂ | ((derivative^[n-2]) (monicPolynomial n a)).eval z = 0}.ncard = 2 :=
      quad.1.trans (by omega)
    obtain ⟨x,y,ne,roots⟩ := Set.ncard_eq_two.mp size
    let t := (x+y)/2
    let s : ℂ := (↑‖x-y‖ : ℂ)⁻¹
    have pos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have nz : s ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne')
    have scale : ‖s * (x-t) - s * (y-t)‖ = 1 := by
      rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul]
      simp only [s, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
      exact inv_mul_cancel₀ pos.ne'
    obtain ⟨valid, move⟩ := cov n hn a ha s t nz
    refine ⟨F (s,t), ⟨valid, s*(x-t), s*(y-t), ?_, ?_, ?_, scale⟩,
      ⟨(s,t), ⟨nz, mem_univ _⟩, rfl⟩⟩
    · apply move
      exact (Set.ext_iff.mp roots x).mpr (mem_insert _ _)
    · apply move
      exact (Set.ext_iff.mp roots y).mpr (mem_insert_of_mem _ rfl)
    · dsimp [t]
      ring

end OMA.R_mo_26799_R1_H2_R1
