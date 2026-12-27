import FormalConjectures.Wikipedia.Jacobson

open Matrix Submodule

noncomputable section

private def S : Subring (Matrix (Fin 2) (Fin 2) ℚ_[2]) where
  carrier := {M | M 1 0 = 0 ∧ ‖M 0 0‖ ≤ 1}
  mul_mem' := by
    rintro A B ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by simp [mul_apply, Fin.sum_univ_two, a1, b1], by
      simpa [mul_apply, Fin.sum_univ_two, b1] using mul_le_one₀ a2 (norm_nonneg _) b2⟩
  one_mem' := by simp
  add_mem' := by
    rintro A B ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by simp [a1, b1], (Padic.nonarchimedean _ _).trans (max_le a2 b2)⟩
  zero_mem' := by simp
  neg_mem' := by rintro A ⟨h1,h2⟩; simp [h1,h2]

private abbrev R := ↥S

private def M (a b c : ℚ_[2]) (h : ‖a‖ ≤ 1 := by simp) : R :=
  ⟨!![a, b; 0, c], ⟨rfl,h⟩⟩

lemma J (m : R) (h0 : ‖m.1 0 0‖ < 1) (h11 : m.1 1 1 = 0) : m ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  set t := y.1 0 0 * m.1 0 0 with ht
  have h : ‖t‖ < 1 := by rw [ht,norm_mul]; nlinarith [y.2.2,norm_nonneg (m.1 0 0)]
  have h1 : ‖1 + t‖ = 1 := by rw [Padic.add_eq_max_of_ne] <;> simp [h.le, h.ne']
  have := norm_pos_iff.mp (h1.symm ▸ zero_lt_one)
  refine ⟨M (1 + t)⁻¹ (-((1 + t)⁻¹ * (y.1 0 0 * m.1 0 1))) 1 (by simp [h1]), ?_⟩
  rw [Submodule.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, mul_apply, Fin.sum_univ_two, y.2.1, m.2.1, h11, -cons_mul]
  all_goals first | ring1 | (rw [mul_assoc, ← ht]; field_simp; ring)

lemma E : ∀ (n : ℕ) (β : ℚ_[2]), M 0 β 0 ∈ Ring.jacobson R ^ n
  | 0, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
  | 1, _ => by rw [Submodule.pow_one]; exact J _ (by simp [M]) rfl
  | n + 2, β => by
    rw [Submodule.pow_succ' _ n.succ_ne_zero]
    have h2 : ‖(2 : ℚ_[2])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := 2)
    convert Submodule.mul_mem_mul (J (M 2 0 0 h2.le) h2 rfl) (E (n + 1) (β / 2)) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]; field_simp

private def P (N : Submodule Rᵐᵒᵖ R) : Ideal ℤ_[2] where
  carrier := {a | ∃ m ∈ N, m.1 0 0 = a}
  add_mem' := by rintro _ _ ⟨m, hm, ha⟩ ⟨n, hn, hb⟩; exact ⟨m + n, N.add_mem hm hn, by simp [ha, hb]⟩
  zero_mem' := ⟨0, N.zero_mem, by simp⟩
  smul_mem' := by
    rintro s _ ⟨m, hm, ha⟩
    refine ⟨m * M s 0 0 (PadicInt.norm_le_one s), by simpa [op_smul_eq_mul] using N.smul_mem (.op _) hm, ?_⟩
    simp [M, mul_apply, Fin.sum_univ_two, ha, mul_comm, -cons_mul]

private def Q (N : Submodule Rᵐᵒᵖ R) : Submodule ℚ_[2] (ℚ_[2] × ℚ_[2]) where
  carrier := {v | ∃ m ∈ N, (m.1 0 1,m.1 1 1) = v}
  add_mem' := by rintro _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩; exact ⟨m+n,N.add_mem hm hn,rfl⟩
  zero_mem' := ⟨0,N.zero_mem,rfl⟩
  smul_mem' := by
    rintro t _ ⟨m,hm,rfl⟩
    refine ⟨m * M 0 0 t, by simpa [op_smul_eq_mul] using N.smul_mem (.op _) hm, ?_⟩
    simp [M,mul_apply,Fin.sum_univ_two,mul_comm,-cons_mul]

lemma F : StrictMono (fun N : Submodule Rᵐᵒᵖ R => (P N, Q N)) := fun N N' h =>
  lt_of_le_of_ne ⟨fun _ ⟨m, hm, k⟩ => ⟨m, h.le hm, k⟩, fun _ ⟨m, hm, k⟩ => ⟨m, h.le hm, k⟩⟩ fun he =>
    h.ne <| le_antisymm h.le fun m' hm' => by
      obtain ⟨hP, hQ⟩ := Prod.mk.inj he
      obtain ⟨m, hm, hmm⟩ : (⟨m'.1 0 0, m'.2.2⟩ : ℤ_[2]) ∈ P N := hP ▸ ⟨m', hm', rfl⟩
      obtain ⟨d,hd,e⟩ : (m'.1 0 1,m'.1 1 1) ∈ Q N := hQ ▸ ⟨m',hm',rfl⟩
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      convert N.add_mem (N.smul_mem (.op (M 1 0 0)) hm) (N.smul_mem (.op (M 0 0 1)) hd) using 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [op_smul_eq_mul,M,mul_apply,Fin.sum_univ_two,m.2.1,m'.2.1,hmm,e₁,e₂,-cons_mul]

theorem OMA.solution : type_of% @Jacobson.jacobson_conjecture_of_right_noetherian := fun h => by
  have : IsRightNoetherianRing R := isNoetherian_iff'.mpr F.wellFoundedGT
  have he : M 0 1 0 ∈ ⨅ n : ℕ, Ring.jacobson R ^ n := (Submodule.mem_iInf _).mpr (E · 1)
  rw [h R, Submodule.zero_eq_bot, Submodule.mem_bot] at he
  simpa [M] using congrArg (fun x : R => x.1 0 1) he
