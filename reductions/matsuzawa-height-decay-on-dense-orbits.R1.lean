import OMAStatements.S_matsuzawa_height_decay_on_dense_orbits

-- Credit: @bigdegenenergy
namespace OMA.R_matsuzawa_height_decay_on_dense_orbits_R1

open OMA.S_matsuzawa_height_decay_on_dense_orbits
open AlgebraicGeometry CategoryTheory Filter Topology Height
open scoped ENNReal

/-- The Segre power-orbit case, in the coordinate order 00, 01, 10, 11.
The first factor stays off [1:0], and the second starts at positive height. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p q : ℕ), 2 ≤ p → p < q →
    ∀ u v : Fin 2 → K, u 1 ≠ 0 → 0 < logHeight v →
    ∀ c : ℕ → K, (∀ n, c n ≠ 0) →
    let a : ℕ → Fin 4 → K := fun n => c n •
      ![u 0 ^ (p^n) * v 0 ^ (q^n), u 0 ^ (p^n) * v 1 ^ (q^n),
        u 1 ^ (p^n) * v 0 ^ (q^n), u 1 ^ (p^n) * v 1 ^ (q^n)]
    let F : Fin 3 → MvPolynomial (Fin 4) K :=
      ![MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 1 - MvPolynomial.X 0]
    Tendsto (fun n => heightY 1 F (a n) / heightH (a n)) atTop (𝓝 0)

lemma segre_logHeight {K : Type} [Field K] [NumberField K]
    (x y : Fin 2 → K) (hx : x ≠ 0) (hy : y ≠ 0) :
    logHeight (![x 0 * y 0, x 0 * y 1, x 1 * y 0, x 1 * y 1] : Fin 4 → K) =
      logHeight x + logHeight y := by
  have ex : (![x 0, x 1] : Fin 2 → K) = x := by ext i; fin_cases i <;> rfl
  have ey : (![y 0, y 1] : Fin 2 → K) = y := by ext i; fin_cases i <;> rfl
  have h := mulHeight_mul_mulHeight (by rwa [ex]) (by rwa [ey])
  rw [ex, ey] at h
  simp only [logHeight_eq_log_mulHeight, ← h,
    Real.log_mul (mulHeight_pos x).ne' (mulHeight_pos y).ne']

private theorem segre_power_decay : H1 := by
  intro K _ _ p q hp hpq u v hu hv c hc a F
  classical
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, logHeight_zero] at hv
    exact (lt_irrefl _ hv)
  have heval : ∀ z : Fin 4 → K,
      (fun j => MvPolynomial.eval z (F j)) = ![z 2, z 3, z 1 - z 0] := by
    intro z
    ext j
    fin_cases j <;> simp [F]
  have hhom : ∀ j, (F j).IsHomogeneous 1 := by
    intro j
    fin_cases j
    · exact MvPolynomial.isHomogeneous_X K (2 : Fin 4)
    · exact MvPolynomial.isHomogeneous_X K (3 : Fin 4)
    · exact (MvPolynomial.isHomogeneous_X K (1 : Fin 4)).sub
        (MvPolynomial.isHomogeneous_X K (0 : Fin 4))
  obtain ⟨C, hC⟩ := logHeight_eval_le' hhom
  have hseg : ∀ n, logHeight (a n) = (p : ℝ)^n * logHeight u + (q : ℝ)^n * logHeight v := by
    intro n
    have hU : u ^ (p^n) ≠ 0 := by
      intro h
      exact (pow_ne_zero _ hu) (congrFun h 1)
    have hV : v ^ (q^n) ≠ 0 := by
      intro h
      apply hv0
      ext j
      exact eq_zero_of_pow_eq_zero (congrFun h j)
    dsimp only [a]
    rw [logHeight_smul_eq_logHeight _ (hc n)]
    simpa only [logHeight_pow, Nat.cast_pow, Pi.pow_apply] using segre_logHeight _ _ hU hV
  have hfast : ∀ n, (q : ℝ)^n * logHeight v ≤ logHeight (fun j => MvPolynomial.eval (a n) (F j)) := by
    intro n
    let e : Fin 2 → Fin 3 := fun i => i.castSucc
    have he : (fun j => MvPolynomial.eval (a n) (F j)) ∘ e =
        (c n * u 1 ^ (p^n)) • (v ^ (q^n)) := by
      rw [heval]
      ext i
      fin_cases i <;> simp [e, a, mul_assoc]
    have h := logHeight_comp_le e (fun j => MvPolynomial.eval (a n) (F j))
    rw [he, logHeight_smul_eq_logHeight _ (mul_ne_zero (hc n) (pow_ne_zero _ hu)),
      logHeight_pow, Nat.cast_pow] at h
    exact h
  have hq : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlim₁ : Tendsto (fun n : ℕ => ((p : ℝ) / q)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hq0).2 (by exact_mod_cast hpq))
  have hlim₂ : Tendsto (fun n : ℕ => (1 / (q : ℝ))^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hq0).2 hq)
  have hlim : Tendsto (fun n : ℕ => ((p : ℝ) / q)^n * (logHeight u / logHeight v) +
      (1 / (q : ℝ))^n * (max C 0 / logHeight v)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      (hlim₁.mul_const (logHeight u / logHeight v)).add
        (hlim₂.mul_const (max C 0 / logHeight v))
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ hlim
  · intro n
    change |heightY 1 F (a n) / heightH (a n)| ≤ _
    have hfpos : 0 < (q : ℝ)^n * logHeight v := mul_pos (pow_pos hq0 _) hv
    have hden : (q : ℝ)^n * logHeight v ≤ heightH (a n) := by
      unfold heightH
      rw [hseg]
      exact le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
    have hnum : |heightY 1 F (a n)| ≤ (p : ℝ)^n * logHeight u + max C 0 := by
      have hlow := hC (a n)
      have hupp := hfast n
      simp only [heightY, Nat.cast_one, one_mul] at hlow ⊢
      rw [hseg n] at hlow
      rw [abs_le, hseg n]
      constructor <;> linarith [le_max_left C 0, le_max_right C 0,
        show 0 ≤ (p : ℝ)^n * logHeight u by positivity]
    rw [abs_div, abs_of_pos (hfpos.trans_le hden)]
    calc
      _ ≤ ((p : ℝ)^n * logHeight u + max C 0) / ((q : ℝ)^n * logHeight v) :=
        div_le_div₀ (by positivity) hnum hfpos hden
      _ = ((p : ℝ) / q)^n * (logHeight u / logHeight v) +
          (1 / (q : ℝ))^n * (max C 0 / logHeight v) := by
        simp only [div_pow, one_pow]
        field_simp [hq0.ne', hv.ne']

/-- The open remainder: the orbit and generators do not have the indicated
Segre power presentation. Heterogeneous equalities account for the ambient
coordinate count and generator count being quantified in the target. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Scheme) (i : X ⟶ PSpace K N), IsNice i →
    ∀ f : X ⟶ X, f ≫ i ≫ toSpecK K N = i ≫ toSpecK K N → Surjective f →
    ∀ (r d : ℕ) (F : Fin r → MvPolynomial (Fin (N+1)) K), (∀ j, (F j).IsHomogeneous d) →
      (zeroSet i F).Nonempty → (∀ y ∈ zeroSet i F, 2 ≤ ringKrullDim (X.presheaf.stalk y)) →
    ∀ x : Spec (.of K) ⟶ X, x ≫ i ≫ toSpecK K N = 𝟙 _ →
      Dense (Set.range fun n : ℕ => iter f n (pt x)) →
    ∀ a : ℕ → Fin (N+1) → K, (∀ n, HasCoords (i (iter f n (pt x))) (a n)) →
      eSub f (zeroSet i F) < limsup (fun n : ℕ => ENNReal.ofReal (heightH (a n)) ^ (1 / (n : ℝ))) atTop →
      (¬ (N = 3 ∧ r = 3 ∧ d = 1 ∧ HEq F
        (![MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 1 - MvPolynomial.X 0] :
          Fin 3 → MvPolynomial (Fin 4) K) ∧
        ∃ (p q : ℕ) (u v : Fin 2 → K) (c : ℕ → K),
          2 ≤ p ∧ p < q ∧ u 1 ≠ 0 ∧ 0 < logHeight v ∧ (∀ n, c n ≠ 0) ∧
          HEq a (fun n : ℕ => (c n •
            ![u 0 ^ (p^n) * v 0 ^ (q^n), u 0 ^ (p^n) * v 1 ^ (q^n),
              u 1 ^ (p^n) * v 0 ^ (q^n), u 1 ^ (p^n) * v 1 ^ (q^n)] : Fin 4 → K)))) →
      Tendsto (fun n : ℕ => heightY d F (a n) / heightH (a n))
        (atTop ⊓ 𝓟 {n : ℕ | iter f n (pt x) ∉ zeroSet i F}) (𝓝 0)

/-- Split on the arithmetic coordinate presentation, using the full-sequence
limit in the Segre case and restricting it to the required filter. -/
theorem main : H1 → H2 → type_of% @OMA.S_matsuzawa_height_decay_on_dense_orbits.main := by
  classical
  intro h1 h2 K _ _ N X i hi f hf hs r d F hF hY hcod x hx hd a ha hgap
  by_cases h : N = 3 ∧ r = 3 ∧ d = 1 ∧ HEq F
      (![MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 1 - MvPolynomial.X 0] :
        Fin 3 → MvPolynomial (Fin 4) K) ∧
      ∃ (p q : ℕ) (u v : Fin 2 → K) (c : ℕ → K),
        2 ≤ p ∧ p < q ∧ u 1 ≠ 0 ∧ 0 < logHeight v ∧ (∀ n, c n ≠ 0) ∧
        HEq a (fun n : ℕ => (c n •
          ![u 0 ^ (p^n) * v 0 ^ (q^n), u 0 ^ (p^n) * v 1 ^ (q^n),
            u 1 ^ (p^n) * v 0 ^ (q^n), u 1 ^ (p^n) * v 1 ^ (q^n)] : Fin 4 → K))
  · rcases h with ⟨rfl, rfl, rfl, hF', p, q, u, v, c, hp, hpq, hu, hv, hc, ha'⟩
    cases eq_of_heq hF'
    cases eq_of_heq ha'
    exact (h1 K p q hp hpq u v hu hv c hc).mono_left inf_le_left
  · exact h2 K N X i hi f hf hs r d F hF hY hcod x hx hd a ha hgap h

end OMA.R_matsuzawa_height_decay_on_dense_orbits_R1
