import OMAStatements.S_mo_26799
import Mathlib

/-!
# Connectedness of the strict-convex root locus in degree two

The quadratic condition is exactly that there are two distinct complex
roots. Ordered pairs of distinct roots are parametrized by a complex root
and a nonzero complex difference. Vieta's map takes this connected domain
continuously onto the exact coefficient locus. The cubic and higher-degree
conditions remain separate.
-/

namespace OMA.R_mo_26799_R1

open OMA.S_mo_26799 Set Polynomial

private def Locus (n : ℕ) : Set (Fin n → ℂ) :=
  {a | ∀ k : ℕ, k + 2 ≤ n →
    rootsInStrictConvexPosition ((Polynomial.derivative^[k]) (monicPolynomial n a)) (n - k)}

private def coeffs (uv : ℂ × ℂ) (i : Fin 2) : ℂ :=
  if i = 0 then uv.1 * (uv.1 + uv.2) else -(uv.1 + (uv.1 + uv.2))

private theorem eval_quadratic (a : Fin 2 → ℂ) (z : ℂ) :
    (monicPolynomial 2 a).eval z = z ^ 2 + a 0 + a 1 * z := by
  simp [monicPolynomial, Fin.sum_univ_two]
  ring

private theorem roots_of_coeffs (u v : ℂ) :
    {z | (monicPolynomial 2 (coeffs (u, v))).eval z = 0} = {u, u + v} := by
  ext z
  change (monicPolynomial 2 (coeffs (u, v))).eval z = 0 ↔ z ∈ ({u, u + v} : Set ℂ)
  rw [eval_quadratic, show z ^ 2 + coeffs (u, v) 0 + coeffs (u, v) 1 * z =
      (z - u) * (z - (u + v)) by simp [coeffs]; ring]
  simp [mul_eq_zero, sub_eq_zero]

private theorem convex_pair {u w : ℂ} (h : u ≠ w) :
    ∀ z ∈ ({u, w} : Set ℂ), z ∉ convexHull ℝ (({u, w} : Set ℂ) \ {z}) := by
  intro z hz
  rcases mem_insert_iff.mp hz with hzu | hz
  · subst z
    rw [show ({u, w} : Set ℂ) \ {u} = {w} by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hn⟩ => hx.resolve_left hn, fun hx => ⟨Or.inr hx, hx ▸ h.symm⟩⟩,
      convexHull_singleton]
    exact fun hmem => h (mem_singleton_iff.mp hmem)
  · have hzw : z = w := mem_singleton_iff.mp hz
    subst z
    rw [show ({u, w} : Set ℂ) \ {w} = {u} by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hn⟩ => hx.resolve_right hn, fun hx => ⟨Or.inl hx, hx ▸ h⟩⟩,
      convexHull_singleton]
    exact fun hmem => h (mem_singleton_iff.mp hmem).symm

private theorem mem_quadratic (a : Fin 2 → ℂ) :
    a ∈ Locus 2 ↔ rootsInStrictConvexPosition (monicPolynomial 2 a) 2 := by
  constructor
  · intro h
    simpa using h 0 (by decide)
  · intro h k hk
    have he : k = 0 := by omega
    subst k
    simpa using h

private theorem quadratic_image :
    coeffs '' ((univ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ)) = Locus 2 := by
  ext a
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    have hv : v ≠ 0 := by simpa using huv.2
    have hne : u ≠ u + v := by intro he; exact hv (by linear_combination he.symm)
    apply (mem_quadratic _).mpr
    unfold rootsInStrictConvexPosition
    rw [roots_of_coeffs]
    exact ⟨ncard_pair hne, convex_pair hne⟩
  · intro ha
    have h := (mem_quadratic a).mp ha
    obtain ⟨u, w, hne, hroots⟩ := ncard_eq_two.mp h.1
    have hu : (monicPolynomial 2 a).eval u = 0 := by
      change u ∈ {z | (monicPolynomial 2 a).eval z = 0}
      rw [hroots]
      exact mem_insert _ _
    have hw : (monicPolynomial 2 a).eval w = 0 := by
      change w ∈ {z | (monicPolynomial 2 a).eval z = 0}
      rw [hroots]
      exact mem_insert_of_mem _ rfl
    rw [eval_quadratic] at hu hw
    have hfactor : (u - w) * (u + w + a 1) = 0 := by linear_combination hu - hw
    have hsum : u + w + a 1 = 0 := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne)
    have h₁ : a 1 = -(u + w) := by linear_combination hsum
    have h₀ : a 0 = u * w := by rw [h₁] at hu; linear_combination hu
    refine ⟨(u, w - u), ⟨mem_univ _, by simpa using sub_ne_zero.mpr hne.symm⟩, ?_⟩
    funext i
    fin_cases i
    · simp [coeffs, h₀]
    · simp [coeffs, h₁]

private theorem quadratic_connected : IsConnected (Locus 2) := by
  rw [← quadratic_image]
  have hpuncture : IsConnected (({0} : Set ℂ)ᶜ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp) 0
  have hcont : Continuous coeffs := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [coeffs, hi, if_true]
      fun_prop
    · simp only [coeffs, hi, if_false]
      fun_prop
  exact (isConnected_univ.prod hpuncture).image coeffs hcont.continuousOn

private theorem lowDegree (n : ℕ) (hn : n ≤ 2) : IsConnected (Locus n) := by
  by_cases he : n = 2
  · subst n
    exact quadratic_connected
  have hU : Locus n = univ := by
    ext a
    refine ⟨fun _ => mem_univ _, fun _ k hk => ?_⟩
    omega
  rw [hU]
  exact isConnected_univ

/-- The strictly convex root locus for a cubic and its first derivative. -/
def H1 : Prop := IsConnected (Locus 3)

/-- Connectedness in degrees four and above. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → IsConnected (Locus n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_26799.main := by
  intro h₁ h₂ n
  change IsConnected (Locus n)
  by_cases hn : n ≤ 2
  · exact lowDegree n hn
  by_cases he : n = 3
  · subst n
    exact h₁
  exact h₂ n (by omega)

end OMA.R_mo_26799_R1
