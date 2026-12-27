import OMAStatements.S_mo_445453

section
open OMA.S_mo_445453 Complex

theorem mo445453_D (p : ℂ × ℂ) (hp : p ∈ Omega) : 2 * p.1 - p.2 ^ 2 + 1 ≠ 0 := fun h => by
  have := congrArg re h
  simp [sq] at this
  nlinarith [hp.out]

theorem mo445453_key (p : ℂ × ℂ) (hD : 2 * p.1 - p.2 ^ 2 + 1 ≠ 0) : Phi p ∈ Ball ↔ p ∈ Omega := by
  simp [Ball, Omega, Phi, ← add_div, div_lt_one (normSq_pos.2 hD)]
  simp [normSq_apply, sq]
  constructor <;> intro <;> linarith

theorem mo445453_one (q : ℂ × ℂ) (hq : q ∈ Ball) : 1 - q.1 ≠ 0 :=
  sub_ne_zero.2 fun h => by
    simp [Ball, ← h, normSq_apply] at hq
    nlinarith

theorem mo445453_inv (q : ℂ × ℂ) (hq : q ∈ Ball) : Psi q ∈ Omega ∧ Phi (Psi q) = q := by
  have h := mo445453_one q hq
  have e : 2 * (Psi q).1 - (Psi q).2 ^ 2 + 1 = 2 / (1 - q.1) := by
    unfold Psi
    field_simp
    ring
  have r : Phi (Psi q) = q := by
    rw [Phi, e]
    simp only [Psi, Prod.ext_iff]
    field_simp
    ring_nf
    trivial
  exact ⟨(mo445453_key _ (e ▸ div_ne_zero two_ne_zero h)).1 (by rwa [r]), r⟩

theorem OMA.solution : type_of% @OMA.S_mo_445453.main :=
  ⟨fun p hp => (mo445453_key p (mo445453_D p hp)).2 hp,
    fun q hq => (mo445453_inv q hq).1,
    fun p hp => by
      have hD := mo445453_D p hp
      simp [Psi, Phi, one_sub_div hD, Prod.ext_iff]
      constructor <;> field_simp <;> ring,
    fun q hq => (mo445453_inv q hq).2,
    by
      unfold Phi
      simp only [div_eq_mul_inv]
      fun_prop (disch := exact mo445453_D),
    by
      unfold Psi
      simp only [div_eq_mul_inv, ← inv_pow]
      fun_prop (disch := exact mo445453_one),
    fun l m k p hp => by
      simp [Omega, jac, sq] at *
      linarith,
    by
      intros
      funext p
      push_cast [Function.comp, jac]
      ring_nf,
    by ext <;> simp [jac]⟩

end
