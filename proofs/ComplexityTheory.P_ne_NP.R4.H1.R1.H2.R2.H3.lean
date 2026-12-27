import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2

-- Proof of ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H3 (shortened)
-- Credit: @jacobtop-tcg
-- Credit: @aasper03

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H3 := by
  intro f hf k
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((2 * n ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
    (tendsto_order.mp (by
      simpa [mul_div_assoc] using
        (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).const_mul 2)).2
      1 (by norm_num) |>.mono fun _ h => h.le
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N0 1, fun n hn guess => ?_⟩
  have h1 : (Finset.univ.filter fun y : Fin (2 * n) → Bool =>
      f (guess (List.ofFn y)) = List.ofFn y).card ≤ 2 ^ n := by
    have hinj : Function.Injective (List.ofFn : (Fin (2 * n) → Bool) → List Bool) :=
      fun _ _ h => funext fun i => by simpa [List.getElem?_ofFn, i.isLt] using congrArg (·[i.val]?) h
    calc _ = ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
              f (guess (List.ofFn y)) = List.ofFn y).image List.ofFn).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.image fun x : Fin n → Bool => f (List.ofFn x)).card :=
          Finset.card_le_card fun l hl => by
            rcases Finset.mem_image.mp hl with ⟨y, hy, rfl⟩
            have hy' := (Finset.mem_filter.mp hy).2
            have hlen : (guess (List.ofFn y)).length = n := by
              have := hf (guess (List.ofFn y)); rw [hy', List.length_ofFn] at this; omega
            refine Finset.mem_image.mpr ⟨fun i => (guess (List.ofFn y))[i.val]'(by omega),
              Finset.mem_univ _, ?_⟩
            have hx : List.ofFn (fun i : Fin n => (guess (List.ofFn y))[i.val]'(by omega)) =
                guess (List.ofFn y) := List.ext_getElem (by simp [hlen]) (by simp)
            rw [hx, hy']
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  have h2 : (2 : ℚ) * (n : ℚ) ^ k ≤ (2 : ℚ) ^ n := by
    exact_mod_cast (div_le_one (by positivity : (0 : ℝ) < 2 ^ n)).mp (hN0 n (le_trans (le_max_left _ _) hn))
  have hq : (n : ℚ) ^ k > 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    positivity
  have h2n : (0 : ℚ) < 2 ^ n := by positivity
  calc _ ≤ (2 : ℚ) ^ n / 2 ^ (2 * n) :=
          div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    _ = 1 / 2 ^ n := by rw [two_mul, pow_add]; field_simp
    _ ≤ (1 / (n : ℚ) ^ k) / 2 := by
        rw [div_div, mul_comm ((n : ℚ) ^ k) 2]
        exact one_div_le_one_div_of_le (by positivity) h2
