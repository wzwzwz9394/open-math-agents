import OMAStatements.S_mo_322267

section

open OMA.S_mo_322267 Polynomial

namespace OMA.P322267

/-- Definition of a sequence by strong recursion. -/
lemma strong_rec {T : Type} [Inhabited T] (Φ : ℕ → (ℕ → T) → T)
    (hΦ : ∀ g u v, (∀ r < g, u r = v r) → Φ g u = Φ g v) : ∃ u : ℕ → T, ∀ g, u g = Φ g u :=
  ⟨fun g => Nat.strongRec (fun g ih => Φ g fun r => if h : r < g then ih r h else default) g,
    fun g => (Nat.strongRec_eq _ g).trans (hΦ _ _ _ fun r hr => by simp [hr])⟩

variable {A : Type} [CommRing A] [Algebra ℚ A] {c : A} {p p' : A[X]} {n n' m m' : ℕ} {q q' : ℚ}

instance : IsAddTorsionFree A := .of_module_rat A

lemma nat_cancel (hn : n ≠ 0) {a b : A} (h : (n : A) * a = n * b) : a = b :=
  nsmul_right_injective hn (by simpa [nsmul_eq_mul] using h)

/-- The antiderivative without constant term. -/
noncomputable def integ (p : A[X]) : A[X] :=
  ∑ n ∈ Finset.range (p.natDegree + 1), monomial (n + 1) (algebraMap ℚ A (n + 1)⁻¹ * p.coeff n)

lemma derivative_integ (p : A[X]) : derivative (integ p) = p := by
  rw [integ, derivative_sum]
  conv_rhs => rw [p.as_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_monomial, Nat.add_sub_cancel, mul_right_comm, ← map_natCast (algebraMap ℚ A),
    ← map_mul, Nat.cast_succ, inv_mul_cancel₀ n.cast_add_one_ne_zero, map_one, one_mul]

lemma eq_of_derivative (h : derivative p = derivative p') (h0 : p.eval 0 = p'.eval 0) : p = p' :=
  sub_eq_zero.1 <| (eq_C_of_derivative_eq_zero (by simp [h])).trans
    (by simp [coeff_zero_eq_eval_zero, h0])

/-- The right hand side of the anomaly equation. -/
noncomputable def rhs (θ : Derivation ℚ A A) (c s h f₁ : A) (F : ℕ → A[X]) (g : ℕ) : A[X] :=
  cov θ c s h (dF θ c s h f₁ F (g - 1)) +
      ∑ r ∈ Finset.Ioo 0 g, dF θ c s h f₁ F r * dF θ c s h f₁ F (g - r)

lemma rhs_congr (θ : Derivation ℚ A A) (c s h f₁ : A) {F F' : ℕ → A[X]} {g : ℕ} (hg : 2 ≤ g)
    (H : ∀ r < g, 2 ≤ r → F r = F' r) : rhs θ c s h f₁ F g = rhs θ c s h f₁ F' g := by
  have e : ∀ r, 0 < r → r < g → dF θ c s h f₁ F r = dF θ c s h f₁ F' r := fun r h0 h1 => by
    rcases eq_or_ne r 1 with rfl | h2
    · rw [dF, dF, if_pos rfl, if_pos rfl]
    · simp only [dF, if_neg h2, H r h1 (by omega)]
  rw [rhs, rhs, e (g - 1) (by omega) (by omega)]
  congr 1
  exact Finset.sum_congr rfl fun r hr => by
    rw [Finset.mem_Ioo] at hr; rw [e r hr.1 hr.2, e (g - r) (by omega) (by omega)]

/-- `p` has degree at most `n` and coefficient `q c ^ m` there. -/
def Lead (c : A) (p : A[X]) (n : ℕ) (q : ℚ) (m : ℕ) : Prop :=
  p.natDegree ≤ n ∧ p.coeff n = algebraMap ℚ A q * c ^ m

lemma lead_mul (hp : Lead c p n q m) (hq : Lead c p' n' q' m') :
    Lead c (p * p') (n + n') (q * q') (m + m') :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by
    rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2, map_mul, pow_add]; ring⟩

lemma lead_add (hp : Lead c p n q m) (hq : Lead c p' n q' m) : Lead c (p + p') n (q + q') m :=
  ⟨natDegree_add_le_of_degree_le hp.1 hq.1, by rw [coeff_add, hp.2, hq.2, map_add, add_mul]⟩

lemma lead_sum {S : Finset ℕ} {P : ℕ → A[X]} {Q : ℕ → ℚ} (H : ∀ i ∈ S, Lead c (P i) n (Q i) m) :
    Lead c (∑ i ∈ S, P i) n (∑ i ∈ S, Q i) m :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (H i hi).1, by
    rw [finsetSum_coeff, map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => (H i hi).2⟩

lemma lead_der (θ : Derivation ℚ A A) (s h : A) (hp : Lead c p (n + 1) q m) :
    Lead c (der θ c s h p) (n + 2) ((n + 1) * q) (m + 1) := by
  have h1 : (p.sum fun n a => monomial n (θ a)).natDegree ≤ n + 1 :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans ((le_natDegree_of_mem_supp i hi).trans hp.1)
  have h2 := (natDegree_derivative_le p).trans (Nat.sub_le_of_le_add hp.1)
  have h3 : (C c * X ^ 2 - 2 * C s * X + C h).natDegree ≤ 2 := by compute_degree
  refine ⟨natDegree_add_le_of_degree_le (h1.trans (by omega)) (natDegree_mul_le_of_le h2 h3), ?_⟩
  rw [der, coeff_add, coeff_eq_zero_of_natDegree_lt (h1.trans_lt (by omega : n + 1 < n + 2)),
    coeff_mul_add_eq_of_natDegree_le h2 h3, coeff_derivative, hp.2]
  simp [mul_assoc]; ring

lemma lead_cov (θ : Derivation ℚ A A) (s h : A) (hp : Lead c p (n + 1) q m) :
    Lead c (cov θ c s h p) (n + 2) ((n + 1 + 1) * q) (m + 1) := by
  have h1 : (C c * X - C s).natDegree ≤ 1 := by compute_degree
  have h2 := lead_der θ s h hp
  refine ⟨natDegree_add_le_of_degree_le h2.1 ((natDegree_mul_le_of_le h1 hp.1).trans (by omega)), ?_⟩
  rw [cov, coeff_add, h2.2, show n + 2 = 1 + (n + 1) by omega,
    coeff_mul_add_eq_of_natDegree_le h1 hp.1, hp.2]
  simp [coeff_C]; ring

lemma lead_int (H : Lead c (2 * derivative p) n (2 * q) m) : Lead c p (n + 1) (q / (n + 1)) m := by
  have e : ∀ i, (2 * derivative p).coeff i = ((2 * (i + 1) : ℕ) : A) * p.coeff (i + 1) := fun i => by
    rw [coeff_ofNat_mul, coeff_derivative]; push_cast; ring
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, nat_cancel (n := 2 * (n + 1)) (by omega) ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine nat_cancel (n := 2 * (i + 1)) (by omega) ?_
    rw [← e, mul_zero, coeff_eq_zero_of_natDegree_lt (H.1.trans_lt (by omega : n < i))]
  · rw [← e, H.2, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul]
    congr 2
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ n.cast_add_one_ne_zero]

end OMA.P322267

open OMA.P322267 in
theorem OMA.solution : type_of% @OMA.S_mo_322267.main := by
  obtain ⟨b, hb⟩ := strong_rec (T := ℚ) (fun g b => if g < 2 then 1 / 2 else
    ((3 * g - 4) * b (g - 1) + ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r)) / 2) fun g u v h =>
      ite_congr rfl (fun _ => rfl) fun hg => by
        rw [h (g - 1) (by omega)]
        congr 2
        exact Finset.sum_congr rfl fun r hr => by
          rw [Finset.mem_Ioo] at hr; rw [h r hr.2, h (g - r) (by omega)]
  have h1 : b 1 = 1 / 2 := hb 1
  have h3 : ∀ g, 2 ≤ g → 2 * b g = (3 * g - 4) * b (g - 1) + ∑ r ∈ Finset.Ioo 0 g, b r * b (g - r) :=
    fun g hg => by rw [hb g, if_neg (by omega)]; ring
  have hp : ∀ g, 0 < b g := fun g => Nat.strong_induction_on g fun g ih => by
    rw [hb]
    split_ifs with hg
    · norm_num
    have := Finset.sum_nonneg fun r (hr : r ∈ Finset.Ioo 0 g) =>
      (mul_pos (ih r (Finset.mem_Ioo.1 hr).2) (ih (g - r) (by simp at hr; omega))).le
    have := ih (g - 1) (by omega)
    have : (2 : ℚ) ≤ g := by exact_mod_cast not_lt.1 hg
    nlinarith
  refine ⟨b, h1, fun g _ => hp g, h3, ?_⟩
  intro A _ _ θ c s h f₁
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · obtain ⟨F, hF⟩ := strong_rec (T := A[X]) (fun g F => if 2 ≤ g then
      C (f g) + integ ((2⁻¹ : ℚ) • rhs θ c s h f₁ F g) else 0) fun g u v H =>
        ite_congr rfl (fun hg => by rw [rhs_congr θ c s h f₁ hg fun r hr _ => H r hr]) fun _ => rfl
    have hA : Anomaly θ c s h f₁ F := fun g hg => by
      rw [hF g, if_pos hg, derivative_add, derivative_C, zero_add, derivative_integ, two_mul,
        ← add_smul]
      norm_num
      rfl
    have h0 : ∀ g, 2 ≤ g → (F g).eval 0 = f g := fun g hg => by rw [hF g, if_pos hg]; simp [integ, eval_finsetSum]
    exact ⟨F, ⟨hA, h0⟩, fun F' ⟨hA', h0'⟩ g => Nat.strong_induction_on g fun g ih hg =>
      eq_of_derivative (nat_cancel two_ne_zero (by
        rw [Nat.cast_ofNat, hA g hg, hA' g hg]; exact rhs_congr θ c s h f₁ hg ih))
        ((h0' g hg).trans (h0 g hg).symm)⟩
  · have key : ∀ g, 1 ≤ g → Lead c (dF θ c s h f₁ F g) (3 * g - 2) (b g) (2 * g - 1) ∧
        (2 ≤ g → Lead c (F g) (3 * g - 3) (b g / (3 * g - 3)) (2 * g - 2)) :=
      fun g => Nat.strong_induction_on g fun g ih hg => by
        rcases Nat.lt_or_ge g 2 with h2 | h2
        · obtain rfl : g = 1 := by omega
          exact ⟨⟨natDegree_linear_le, by
            rw [dF, if_pos rfl, h1, coeff_add, coeff_C_mul_X, coeff_C]; norm_num⟩, fun _ => by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
        have p1 := (ih (k + 2 - 1) (by omega) (by omega)).1
        rw [show 3 * (k + 2 - 1) - 2 = 3 * k + 1 by omega] at p1
        have hR : Lead c (2 * derivative (F (k + 2))) (3 * k + 2) (2 * b (k + 2)) (2 * k + 2) := by
          rw [hF (k + 2) h2, h3 (k + 2) h2]
          refine lead_add ?_ (lead_sum fun r hr => ?_)
          · convert lead_cov θ s h p1 using 1 <;> first | omega | (push_cast; ring)
          · rw [Finset.mem_Ioo] at hr
            convert lead_mul (ih r hr.2 hr.1).1 (ih (k + 2 - r) (by omega) (by omega)).1 using 1 <;>
              omega
        have hQ := lead_int hR
        refine ⟨?_, fun _ => by convert hQ using 1 <;> first | omega | (push_cast; ring)⟩
        rw [dF, if_neg (by omega)]
        convert lead_der θ s h hQ using 1 <;> first | omega | field_simp
    refine ⟨fun g hg => ((key g (by omega)).2 hg).1, fun g hg => ((key g (by omega)).2 hg).2, ?_⟩
    have h5 := ((key 2 (by norm_num)).2 le_rfl).2
    rw [show b 2 = 5 / 8 by
      rw [hb, if_neg (by norm_num), show Finset.Ioo 0 2 = {1} by decide]; norm_num [h1]] at h5
    norm_num at h5 ⊢
    exact h5

end
