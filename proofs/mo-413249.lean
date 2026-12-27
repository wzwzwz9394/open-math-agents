import OMAStatements.S_mo_413249

section
open Finset OMA.S_mo_413249

lemma kloost_eq_stdAddChar_sum {c : ℕ} [NeZero c] (n m : ℤ) :
    kloosterman c n m = ∑ x : (ZMod c)ˣ, ZMod.stdAddChar (n * x + m * ↑x⁻¹ : ZMod c) := by
  simp [kloosterman, NeZero.one_le, eChar, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    mul_div_assoc, -ZMod.natCast_val]

lemma kloost_norm_le_totient (c : ℕ) (n m : ℤ) (hc : 1 ≤ c) :
    ‖kloosterman c n m‖ ≤ c.totient := by
  have : NeZero c := ⟨by omega⟩
  rw [kloost_eq_stdAddChar_sum]
  exact (norm_sum_le _ _).trans (by simp)

lemma phase_norm_eq_one (t r : ℝ) : ‖Complex.exp (-Complex.I * t * r)‖ = 1 := by
  simp [Complex.norm_exp]

lemma phase_sub_norm_le (t a b : ℝ) :
    ‖Complex.exp (-Complex.I * t * a) - Complex.exp (-Complex.I * t * b)‖ ≤ |t| * |b - a| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (b - a))
  rwa [show Complex.I * (t * (b - a) : ℝ) = -Complex.I * t * a - -Complex.I * t * b by
    push_cast; ring, Complex.exp_sub, div_sub_one (Complex.exp_ne_zero _), norm_div,
    phase_norm_eq_one, div_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at this

lemma abel_summation_identity (M N : ℕ) (n m : ℤ) (t : ℝ) (_ : 1 ≤ M) (h : M ≤ N) :
    oscKloost M N n m t =
      partialKloost M N n m * Complex.exp (-Complex.I * t * Real.log N) +
      ∑ c ∈ Ico M N, partialKloost M c n m *
          (Complex.exp (-Complex.I * t * Real.log c) -
           Complex.exp (-Complex.I * t * Real.log ((c + 1 : ℕ) : ℝ))) := by
  induction N, h using Nat.le_induction with
  | base => simp [oscKloost, partialKloost]
  | succ k hk ih =>
    simp only [oscKloost, partialKloost] at *
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Ico_succ_top hk, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_413249.main := by
  refine ⟨fun c n m => ?_, fun c n m hc => ?_, fun c n m hc => ?_, kloost_norm_le_totient,
    fun M N n m t hM => ?_, abel_summation_identity, fun M N n m t B hM hMN hB hb => ?_⟩
  · unfold kloosterman
    split_ifs with hc
    · have : NeZero c := ⟨by omega⟩
      exact Fintype.sum_equiv (Equiv.inv _) _ _ (by simp [add_comm])
    · rfl
  · have : NeZero c := ⟨by omega⟩
    simp only [kloost_eq_stdAddChar_sum, map_sum, ← AddChar.map_neg_eq_conj, Int.cast_neg,
      neg_mul, neg_add]
  · have : NeZero c := ⟨by omega⟩
    simp only [kloost_eq_stdAddChar_sum, map_sum, ← AddChar.map_neg_eq_conj]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ (by simp [add_comm])
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun c hc => ?_).trans (by simp))
    have h1 := hM.trans (mem_Icc.1 hc).1
    rw [norm_mul, phase_norm_eq_one, mul_one, norm_div, Complex.norm_natCast,
      div_le_one (by positivity)]
    exact (kloost_norm_le_totient c n m h1).trans (Nat.cast_le.2 c.totient_le)
  · rw [abel_summation_identity M N n m t hM hMN, mul_comm _ B, mul_add, mul_one, mul_sum,
      mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (sum_le_sum fun c hc => ?_)))
    · rw [norm_mul, phase_norm_eq_one, mul_one]
      exact hb N (by simp [hMN])
    rw [norm_mul]
    refine mul_le_mul (hb c (Ico_subset_Icc_self hc)) ((phase_sub_norm_le t _ _).trans ?_)
      (norm_nonneg _) hB
    gcongr
    have h0 : (0 : ℝ) < c := Nat.cast_pos.2 (hM.trans (mem_Ico.1 hc).1)
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log h0 (by simp))),
      ← Real.log_div (by positivity) h0.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by simp [add_div, h0.ne'])

end
