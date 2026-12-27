import OMAReductions.R_matsuzawa_height_decay_on_dense_orbits_R1

/-!
# Height decay for the Segre power-orbit case

Along the Segre product `a n = c n • (u^(p^n) ⊗ v^(q^n))`, the hyperplane height grows as
`p^n * logHeight u + q^n * logHeight v`, while the linear generators `F` contain
`(c n * u 1^(p^n)) • v^(q^n)` as their first two coordinates, so `heightY 1 F (a n)` is bounded
by `p^n * logHeight u + O(1)`. Dividing by `heightH (a n) ≥ q^n * logHeight v` yields decay to 0
since `p < q` and `1 < q`.
-/

open OMA.S_matsuzawa_height_decay_on_dense_orbits
open OMA.R_matsuzawa_height_decay_on_dense_orbits_R1
open Filter Topology Height

theorem OMA.solution : OMA.R_matsuzawa_height_decay_on_dense_orbits_R1.H1 := by
  intro K _ _ p q hp hpq u v hu hv c hc a F
  classical
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, logHeight_zero] at hv
    exact lt_irrefl _ hv
  have hhom : ∀ j, (F j).IsHomogeneous 1 := by
    intro j
    fin_cases j
    · exact MvPolynomial.isHomogeneous_X K (2 : Fin 4)
    · exact MvPolynomial.isHomogeneous_X K (3 : Fin 4)
    · exact (MvPolynomial.isHomogeneous_X K (1 : Fin 4)).sub
        (MvPolynomial.isHomogeneous_X K (0 : Fin 4))
  obtain ⟨C, hC⟩ := logHeight_eval_le' hhom
  have hseg : ∀ n, logHeight (a n) = (p : ℝ) ^ n * logHeight u + (q : ℝ) ^ n * logHeight v := by
    intro n
    have hU : u ^ (p ^ n) ≠ 0 := fun h => pow_ne_zero _ hu (congrFun h 1)
    have hV : v ^ (q ^ n) ≠ 0 := fun h =>
      hv0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun h j))
    dsimp only [a]
    rw [logHeight_smul_eq_logHeight _ (hc n)]
    simpa only [logHeight_pow, Nat.cast_pow, Pi.pow_apply] using segre_logHeight _ _ hU hV
  have hlow_eval : ∀ n,
      (q : ℝ) ^ n * logHeight v ≤ logHeight (fun j => MvPolynomial.eval (a n) (F j)) := by
    intro n
    let e : Fin 2 → Fin 3 := Fin.castSucc
    have he : (fun j => MvPolynomial.eval (a n) (F j)) ∘ e =
        (c n * u 1 ^ (p ^ n)) • (v ^ (q ^ n)) := by
      ext i
      fin_cases i <;> simp [e, F, a, mul_assoc]
    have h := logHeight_comp_le e (fun j => MvPolynomial.eval (a n) (F j))
    rw [he, logHeight_smul_eq_logHeight _ (mul_ne_zero (hc n) (pow_ne_zero _ hu)),
      logHeight_pow, Nat.cast_pow] at h
    exact h
  have hq : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlim1 : Tendsto (fun n : ℕ => ((p : ℝ) / q) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hq0).2 (by exact_mod_cast hpq))
  have hlim2 : Tendsto (fun n : ℕ => (1 / (q : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hq0).2 hq)
  have hlim : Tendsto (fun n : ℕ => ((p : ℝ) / q) ^ n * (logHeight u / logHeight v) +
      (1 / (q : ℝ)) ^ n * (max C 0 / logHeight v)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      (hlim1.mul_const (logHeight u / logHeight v)).add
        (hlim2.mul_const (max C 0 / logHeight v))
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (squeeze_zero (fun _ => abs_nonneg _) ?_ hlim)
  intro n
  change |heightY 1 F (a n) / heightH (a n)| ≤ _
  have hden_pos : 0 < (q : ℝ) ^ n * logHeight v := mul_pos (pow_pos hq0 _) hv
  have hden : (q : ℝ) ^ n * logHeight v ≤ heightH (a n) := by
    unfold heightH
    rw [hseg]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
  have hnum : |heightY 1 F (a n)| ≤ (p : ℝ) ^ n * logHeight u + max C 0 := by
    have h1 := hC (a n)
    have h2 := hlow_eval n
    simp only [heightY, Nat.cast_one, one_mul] at h1 ⊢
    rw [hseg n] at h1 ⊢
    rw [abs_le]
    constructor <;> linarith [le_max_left C 0, le_max_right C 0,
      show 0 ≤ (p : ℝ) ^ n * logHeight u by positivity]
  rw [abs_div, abs_of_pos (hden_pos.trans_le hden)]
  calc
    |heightY 1 F (a n)| / heightH (a n)
        ≤ ((p : ℝ) ^ n * logHeight u + max C 0) / ((q : ℝ) ^ n * logHeight v) :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    _ = ((p : ℝ) / q) ^ n * (logHeight u / logHeight v) +
        (1 / (q : ℝ)) ^ n * (max C 0 / logHeight v) := by
      simp only [div_pow, one_pow]
      field_simp [hq0.ne', hv.ne']
