import OMAStatements.S_mo_378153
-- Same route: powers of a primitive root are compared modulo its order, any two root systems differ by a unique unit,
-- root systems over the algebraic closure come from exp(2 pi i / n), and Galois conjugacy comes from the cyclotomic polynomial.
open OMA.S_mo_378153
theorem p {K : Type} [Field K] {z : K} {n : ℕ+} (h : IsPrimitiveRoot z n) {a b : ℕ} : z ^ a = z ^ b ↔ a ≡ b [MOD n] := by
  obtain ⟨w, rfl⟩ := h.isUnit n.ne_zero
  norm_cast
  rw [pow_eq_pow_iff_modEq, ← (IsPrimitiveRoot.coe_units_iff.1 h).eq_orderOf]
theorem t {K : Type} [Field K] {z x : ℕ+ → K} (h : z ∈ RootSystem K) (k : x ∈ RootSystem K) : ∃ u ∈ ProfUnit, x = act u z := by
  choose u _ a b using fun n => (h.1 n).isPrimitiveRoot_iff.1 (k.1 n)
  refine ⟨u, ⟨a, fun m n => ?_⟩, funext fun n => (b n).symm⟩
  rw [← p (h.1 n), b, ← k.2 m, ← b, pow_right_comm, h.2]
theorem OMA.solution : type_of% @OMA.S_mo_378153.main := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, by
    convert AlgebraicClosure.isAlgebraic ℚ
    rfl
    subsingleton⟩
  refine ⟨fun K _ u h z k => ⟨fun n => (k.1 n).pow_of_coprime _ (h.1 n), fun m n => ?_⟩, fun K _ z h x k => t h k, fun K _ z h u _ v _ => funext_iff.trans (forall_congr' fun n => p (h.1 n)), fun K _ s => ?_, ?_, fun z h u k N => ?_⟩
  · simp only [act]
    rw [pow_right_comm, k.2, p (k.1 n)]
    exact h.2 m n
  · by_cases e : (RootSystem K).Nonempty
    · have ⟨z, h⟩ := e
      have ⟨u, k, e⟩ := t h (x := s ∘ z) ⟨fun n => (h.1 n).map_of_injective s.injective, fun m n => by simp [← map_pow, h.2]⟩
      refine ⟨u, k, fun x l => funext fun n => ?_⟩
      obtain ⟨v, _, rfl⟩ := t h l
      have := congrFun e n
      simp_all [act, pow_right_comm]
    · exact ⟨1, ⟨by simp, fun _ _ => rfl⟩, fun z h => (e ⟨z, h⟩).elim⟩
  · let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
    have (n:ℕ+) : ∃ z, φ z = Complex.exp (2 * Real.pi * Complex.I / (n:ℕ)) := by
      have ⟨η, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
      have ⟨i, _, e⟩ := (h.map_of_injective φ.injective).eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp n n.ne_zero).pow_eq_one
      exact ⟨η ^ i, by simpa using e⟩
    choose z h using this
    refine ⟨z, fun n => .of_map_of_injective (f := φ) (h n ▸ Complex.isPrimitiveRoot_exp n n.ne_zero) φ.injective, fun m n => φ.injective ?_⟩
    simp [h, ← Complex.exp_nat_mul]
    field_simp
  · have ⟨s, e⟩ := isConjRoot_iff_exists_algEquiv.1 (show IsConjRoot ℚ (z N ^ u N) (z N) by
      rw [IsConjRoot, ← Polynomial.cyclotomic_eq_minpoly_rat (h.1 N) N.pos, ← Polynomial.cyclotomic_eq_minpoly_rat ((h.1 N).pow_of_coprime _ (k.1 N)) N.pos])
    refine ⟨s, ?_⟩
    rintro m n rfl
    rw [← (p (h.1 n)).2 (k.2 m n), ← h.2 m n, pow_right_comm, ← e]
    simp
