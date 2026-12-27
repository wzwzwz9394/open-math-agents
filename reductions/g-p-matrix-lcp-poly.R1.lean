import OMAStatements.S_g_p_matrix_lcp_poly

/-!
# P-matrix LCP via the exact positive support

The selector outputs one bit per coordinate. For a proposed set S put
A = M[S,S], D = det A and c = cramer A (-q[S]). The test in H2 compares
only signs, with no division. It uses strict positivity on S but allows
a zero residual outside S, including degenerate instances.

H1 is the algebraic certificate for a single set with positive determinant.
H2 is the search problem. H3 is uniform polynomial-time postprocessing:
given any polynomial-time mask producer, solve the indicated nonsingular
principal system and pad by zeros. H3 has no P-matrix or LCP promise.
It includes the cost of retaining the input, arithmetic and output encoding.
-/

namespace OMA.R_g_p_matrix_lcp_poly_R1

open OMA.S_g_p_matrix_lcp_poly

/-- A candidate has precisely this support iff it is the padded Cramer
vector and the two families of sign tests succeed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) (S : Finset (Fin n)),
    let A := M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
    let c := A.cramer (fun i : S => -q i)
    0 < A.det → ∀ z : Fin n → ℚ,
      (IsLCPSolution M q z ∧ ∀ i, i ∈ S ↔ 0 < z i) ↔
      z = (fun i => if h : i ∈ S then c ⟨i,h⟩ / A.det else 0) ∧
      (∀ i : S, 0 < c i) ∧
      (∀ i, i ∉ S → 0 ≤ (∑ j : S, M i j * c j) + A.det * q i)

/-- Search for a mask using only sign conditions on the input and S.
No vector of rational solution coordinates is supplied to the selector. -/
def H2 : Prop :=
  ∃ f : List Bool → List Bool, PolyTimeFun f ∧
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ), IsPMatrix M →
      ∃ S : Finset (Fin n),
        let A := M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
        let c := A.cramer (fun i : S => -q i)
        f (encodeInstance n M q) = (List.finRange n).map (fun i => decide (i ∈ S)) ∧
        (∀ i : S, 0 < c i) ∧
        (∀ i, i ∉ S → 0 ≤ (∑ j : S, M i j * c j) + A.det * q i)

/-- Compute a rational principal solve from a polynomially selected mask.
This statement also applies to a matrix with negative principal minors. -/
def H3 : Prop :=
  ∀ f : List Bool → List Bool, PolyTimeFun f →
    ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) (S : Finset (Fin n)),
        f (encodeInstance n M q) = (List.finRange n).map (fun i => decide (i ∈ S)) →
        let A := M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
        let c := A.cramer (fun i : S => -q i)
        A.det ≠ 0 →
          g (encodeInstance n M q) =
            encodeVec (fun i : Fin n => if h : i ∈ S then c ⟨i,h⟩ / A.det else 0)

lemma mask_length {n : ℕ} (S : Finset (Fin n)) :
    ((List.finRange n).map (fun i => decide (i ∈ S))).length = n := by
  simp

lemma mask_injective {n : ℕ} :
    Function.Injective (fun S : Finset (Fin n) =>
      (List.finRange n).map (fun i => decide (i ∈ S))) := by
  intro S T eq
  ext i
  have same := List.map_inj_left.mp eq i (List.mem_finRange i)
  simpa using same

/-- The mask condition selects exactly the positive coordinates of a solution.
The equivalence is for the same selector and the same encoding. -/
theorem selector_iff (cert : H1) :
    H2 ↔ ∃ f : List Bool → List Bool, PolyTimeFun f ∧
      ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ), IsPMatrix M →
        ∃ z : Fin n → ℚ, IsLCPSolution M q z ∧
          f (encodeInstance n M q) = (List.finRange n).map (fun i => decide (0 < z i)) := by
  constructor
  · rintro ⟨f, pf, select⟩
    refine ⟨f, pf, fun n M q hp => ?_⟩
    obtain ⟨S, code, good⟩ := select n M q hp
    obtain ⟨sol, support⟩ := (cert n M q S (hp S) _).mpr ⟨rfl, good⟩
    refine ⟨_, sol, code.trans (List.map_inj_left.mpr ?_)⟩
    intro i _
    exact decide_eq_decide.mpr (support i)
  · rintro ⟨f, pf, select⟩
    refine ⟨f, pf, fun n M q hp => ?_⟩
    obtain ⟨z, sol, code⟩ := select n M q hp
    let S := Finset.univ.filter fun i => 0 < z i
    have supp (i : Fin n) : i ∈ S ↔ 0 < z i := by simp [S]
    refine ⟨S, ?_, ((cert n M q S (hp S) z).mp ⟨sol, supp⟩).2⟩
    rw [code]
    exact List.map_inj_left.mpr (fun i _ => decide_eq_decide.mpr (supp i).symm)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_g_p_matrix_lcp_poly.main := by
  rintro cert ⟨f, pf, select⟩ recover
  obtain ⟨g, pg, solve⟩ := recover f pf
  refine ⟨g, pg, fun n M q hp => ?_⟩
  obtain ⟨S, code, good⟩ := select n M q hp
  have valid := (cert n M q S (hp S) _).mpr ⟨rfl, good⟩
  exact ⟨_, valid.1, solve n M q S code (hp S).ne'⟩

end OMA.R_g_p_matrix_lcp_poly_R1
