import OMAStatements.S_mo_223452

open OMA.S_mo_223452

namespace SineEncoding

variable {ι : Type}

-- Combine zero tests without allowing cancellation.
private def both (a b : Expr ι) : Expr ι := .add (.abs a) (.abs b)

private theorem both_zero (w : ι → ℝ) (a b : Expr ι) :
    (both a b).eval w = 0 ↔ a.eval w = 0 ∧ b.eval w = 0 := by
  simp only [both, Expr.eval, add_eq_zero_iff_of_nonneg (abs_nonneg (a.eval w)) (abs_nonneg (b.eval w)),
    abs_eq_zero]

-- The guard only needs to test variables which actually occur in the polynomial.
-- A single decoding function works for both children, including shared variables.
private theorem compile {f : (ι → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ e g : Expr ι, (∀ n : ι → ℕ, g.eval (fun i => (n i : ℝ)) = 0) ∧
      ∀ w : ι → ℝ, g.eval w = 0 → e.eval w = (f (fun i => ⌊|w i|⌋₊) : ℝ) := by
  induction hf with
  | proj i =>
    refine ⟨.abs (.var i), .sin (.mul (.var i) .pi), ?_, ?_⟩
    · intro n
      simp only [Expr.eval, Real.sin_nat_mul_pi]
    · intro w h
      simp only [Expr.eval] at h ⊢
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
      have hw := mul_right_cancel₀ Real.pi_ne_zero hk
      have ha : |w i| = (k.natAbs : ℝ) := by
        rw [← hw, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [ha, Nat.floor_natCast, Int.cast_natCast]
  | const c =>
    exact ⟨.int c, .int 0, fun _ => by simp [Expr.eval], fun _ _ => by rw [Expr.eval]⟩
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨a, g, hg, ha⟩ := ih₁
    obtain ⟨b, t, ht, hb⟩ := ih₂
    refine ⟨.add a (.mul (.int (-1)) b), both g t,
      fun n => (both_zero _ _ _).mpr ⟨hg n, ht n⟩, ?_⟩
    intro w h
    obtain ⟨h₁, h₂⟩ := (both_zero _ _ _).mp h
    simp [Expr.eval, ha w h₁, hb w h₂, sub_eq_add_neg]
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨a, g, hg, ha⟩ := ih₁
    obtain ⟨b, t, ht, hb⟩ := ih₂
    refine ⟨.mul a b, both g t, fun n => (both_zero _ _ _).mpr ⟨hg n, ht n⟩, ?_⟩
    intro w h
    obtain ⟨h₁, h₂⟩ := (both_zero _ _ _).mp h
    rw [Expr.eval, ha w h₁, hb w h₂, Int.cast_mul]

end SineEncoding

open SineEncoding

theorem OMA.solution : type_of% @OMA.S_mo_223452.main := by
  rintro α S ⟨β, p, hp⟩
  obtain ⟨e, g, hg, he⟩ := compile p.isPoly
  refine ⟨β, both g e, fun v => (hp v).trans ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun b => (t b : ℝ), ?_⟩
    have eq : Sum.elim (fun a => (v a : ℝ)) (fun b => (t b : ℝ)) =
        (fun i => ((Sum.elim v t i : ℕ) : ℝ)) := by
      funext i
      cases i <;> rfl
    rw [eq, both_zero]
    refine ⟨hg _, ?_⟩
    rw [he _ (hg _)]
    simpa using congrArg (Int.cast : ℤ → ℝ) ht
  · rintro ⟨x, hx⟩
    obtain ⟨h, hz⟩ := (both_zero _ _ _).mp hx
    refine ⟨fun b => ⌊|x b|⌋₊, ?_⟩
    have eq : (fun i => ⌊|Sum.elim (fun a => (v a : ℝ)) x i|⌋₊) =
        Sum.elim v (fun b => ⌊|x b|⌋₊) := by
      funext i
      cases i <;> simp
    rw [he _ h, eq, Int.cast_eq_zero] at hz
    exact hz
