import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1

/-!
# Lam–Litt prime integrality via a binomial convolution

Credit: @PythonProgrammer77, Codex (GPT-6).
Uses the generator construction of my earlier reduction #371823 and
the factorial estimate from #372244. Here no finite set of primes
is known in advance.

Series integral at p up to Mp for every fixed M and all sufficiently
large p form a differential algebra closed under taking unit inverses.
Inside this algebra place the jet, the variable and the inverse of
the ODE denominator. Take a finite generating space whose derivative
lies in its square. Normalize the constant terms to one and pass to
all ratios u v / w. Their logarithmic derivatives are linear in the
same ratios. Dilation clears this finite matrix.

The factorial coefficients aᵢ(n) are now integers, computed solely by
a binomial convolution with an integer matrix. For each fixed m, at
index pm the p-part of (pm)! is exactly p^m for p > m. This yields
the input of H2. Its conclusion asks for the full p-part at *all*
multiples of every large prime. H1 propagates to the intervening
indices, using only the recurrence. We prove that this is enough
to clear the denominators with an exponential dilation, then return
to the original scalar series.
-/

namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1
open PowerSeries LamLitt Submodule Filter
open scoped Pointwise

lemma prime_algebras : ∃ R : ℕ → Subalgebra ℤ ℚ, ∀ (p : ℕ) (r : ℚ),
    r ∈ R p ↔ r.den.Coprime p := by
  let R (p : ℕ) : Subalgebra ℤ ℚ := {
    carrier := {r : ℚ | r.den.Coprime p}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.add_den_dvd x y)
    mul_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.mul_den_dvd x y)
    algebraMap_mem' := by simp
  }
  exact ⟨R,fun _ _ => Iff.rfl⟩

section
variable (R : ℕ → Subalgebra ℤ ℚ) (hr : ∀ (p : ℕ) (r : ℚ), r ∈ R p ↔ r.den.Coprime p)
variable (W : PowerSeries ℚ → Prop)
    (hw : ∀ f, W f ↔ ∀ M : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n ≤ M*p, coeff n f ∈ R p)

include hr hw in
lemma of_omega {f : PowerSeries ℚ} {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω)
    (h : omegaIntegral ω (PowerSeries.coeff · f)) : W f := by
  apply (hw f).mpr
  intro M
  have he := eventually_comap.mp ((tendsto_atTop.mp hω) (M:ℝ))
  filter_upwards [he] with p hp
  intro hP n hn
  let q : Nat.Primes := ⟨p,hP⟩
  have hw := (le_div_iff₀ (show 0 < ((q:ℕ):ℝ) by exact_mod_cast hP.pos)).mp (hp q rfl)
  apply (hr _ _).mpr
  apply h q n
  have hh : (n:ℝ) ≤ (ω q:ℝ) := le_trans (by exact_mod_cast hn) hw
  exact_mod_cast hh

include hr in
lemma eventually_mem (r : ℚ) : ∀ᶠ p : ℕ in atTop, p.Prime → r ∈ R p := by
  filter_upwards [eventually_gt_atTop r.den] with p hp
  intro h
  apply (hr _ _).mpr
  exact (h.coprime_iff_not_dvd.mpr (fun e => hp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero
    r.den_ne_zero) e))).symm

include hw in
lemma window_mul {f g : PowerSeries ℚ}
    (hf : W f) (hg : W g) : W (f*g) := by
  apply (hw _).mpr
  intro M
  filter_upwards [(hw _).mp hf M,(hw _).mp hg M] with p hp hq
  intro h n hn
  rw [coeff_mul]
  apply (R p).sum_mem
  intro i hi
  have : i.1 + i.2 = n := by simpa using hi
  exact (R p).mul_mem (hp h _ (by omega)) (hq h _ (by omega))

include hw hr in
lemma regular_inv {f : PowerSeries ℚ} (hf : W f) : W f⁻¹ := by
  apply (hw _).mpr
  intro M
  filter_upwards [(hw _).mp hf M,eventually_mem R hr (constantCoeff f)⁻¹] with p hp hr
  intro h n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · exact hr h
    · apply (R p).mul_mem ((R p).neg_mem (hr h))
      apply (R p).sum_mem
      intro i hi
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      split
      · exact (R p).mul_mem (hp h i.1 (by omega)) (ih i.2 ‹_› (by omega))
      exact zero_mem _

include hw in
lemma regular_deriv {f : PowerSeries ℚ} (hf : W f) : W (derivative ℚ f) := by
  apply (hw _).mpr
  intro M
  filter_upwards [(hw _).mp hf (M+1)] with p hp
  intro h n hn
  rw [coeff_derivative]
  apply (R p).mul_mem (hp h _ _)
  · exact (R p).add_mem ((R p).natCast_mem n) (one_mem _)
  rw [add_mul,one_mul]
  have := h.pos
  omega

include hw hr in
lemma stable_space : ∃ S : Subalgebra ℚ (PowerSeries ℚ), ∀ f, f ∈ S ↔ W f := by
  have hc (r : ℚ) : W (C r) := by
    apply (hw _).mpr
    intro M
    filter_upwards [eventually_mem R hr r] with p hp
    intro h n _
    rw [coeff_C]
    split
    · exact hp h
    exact zero_mem _
  let S : Subalgebra ℚ (PowerSeries ℚ) := {
    carrier := {f | W f}
    zero_mem' := by simpa using hc 0
    one_mem' := by simpa using hc 1
    mul_mem' := window_mul R W hw
    add_mem' := by
      intro f g hf hg
      apply (hw _).mpr
      intro M
      filter_upwards [(hw _).mp hf M,(hw _).mp hg M] with p hp hq
      intro h n hn
      rw [map_add]
      exact (R p).add_mem (hp h n hn) (hq h n hn)
    algebraMap_mem' := fun r => hc r }
  exact ⟨S,fun _ => Iff.rfl⟩

end

/-- A polynomial expression in a generating space containing one belongs to a power. -/
lemma exists_power (s : Set (PowerSeries ℚ)) (h1 : 1 ∈ s)
    {f : PowerSeries ℚ} (hf : f ∈ Algebra.adjoin ℚ s) :
    ∃ n : ℕ, f ∈ (span ℚ s) ^ n := by
  have h : 1 ≤ span ℚ s := Submodule.one_le.mpr (subset_span h1)
  have mono : Monotone (fun n : ℕ => span ℚ s ^ n) := fun _ _ hle => pow_le_pow_right₀ h hle
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,by rw [pow_one]; exact subset_span hx⟩
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [pow_one, Algebra.algebraMap_eq_smul_one]
    exact (span ℚ s).smul_mem r (subset_span h1)
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, Submodule.add_mem _ (mono (le_max_left n m) hn)
      (mono (le_max_right n m) hm)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n+m,by rw [pow_add]; exact Submodule.mul_mem_mul hn hm⟩

lemma deriv_power (V : Submodule ℚ (PowerSeries ℚ)) (h1 : 1 ≤ V)
    {d : ℕ} (hD : ∀ y ∈ V, derivative ℚ y ∈ V ^ d) (m : ℕ) :
    ∀ y ∈ V ^ m, derivative ℚ y ∈ V ^ (m + d) := by
  induction m with
  | zero =>
    intro y hy
    rw [pow_zero, Submodule.one_eq_span] at hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp
  | succ m ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply Submodule.add_mem
      · have H : V^m * V^d ≤ V^(m+1+d) := by
          rw [← pow_add]; exact pow_le_pow_right₀ h1 (by omega)
        exact H (Submodule.mul_mem_mul ha (hD _ hb))
      · rw [show m + 1 + d = 1 + (m+d) by omega, pow_add, pow_one]
        exact Submodule.mul_mem_mul hb (ih _ ha)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- Taking a sufficiently large power replaces all polynomial right hand
sides at once by sums of products of two elements of the enlarged space. -/
lemma quadratic_space (s : Set (PowerSeries ℚ)) (hs : s.Finite) (h1 : 1 ∈ s)
    (hDs : ∀ x ∈ s, derivative ℚ x ∈ Algebra.adjoin ℚ s) :
    ∃ V : Submodule ℚ (PowerSeries ℚ), V.FG ∧ s ⊆ V ∧ V ≤ (Algebra.adjoin ℚ s).toSubmodule ∧
      ∀ y ∈ V, derivative ℚ y ∈ V * V := by
  classical
  let U := span ℚ s
  have hone : 1 ≤ U := Submodule.one_le.mpr (subset_span h1)
  have hpow (x : s) : ∃ n : ℕ, derivative ℚ x.val ∈ U ^ n :=
    exists_power s h1 (hDs _ x.property)
  choose d hd using hpow
  let _ := hs.fintype
  obtain ⟨k,hk⟩ := (Set.finite_range d).bddAbove
  have hD : ∀ y ∈ U, derivative ℚ y ∈ U ^ (k+1) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      have hle : d ⟨x,hx⟩ ≤ k := hk (Set.mem_range_self _)
      exact (show U ^ d ⟨x,hx⟩ ≤ U^(k+1) from pow_le_pow_right₀ hone (by omega)) (hd ⟨x,hx⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => change (derivative ℚ).toLinearMap (r • x) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  refine ⟨U ^ (k+1), (Submodule.fg_span hs).pow _, ?_, ?_, ?_⟩
  · intro x hx
    have hle : U^1 ≤ U^(k+1) := pow_le_pow_right₀ hone (by omega)
    rw [pow_one] at hle
    exact hle (subset_span hx)
  · have hU : U ≤ (Algebra.adjoin ℚ s).toSubmodule :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    suffices ∀ j : ℕ, U ^ j ≤ (Algebra.adjoin ℚ s).toSubmodule from this _
    intro j
    induction j with
    | zero => rw [pow_zero]; exact Submodule.one_le.mpr (one_mem (Algebra.adjoin ℚ s))
    | succ j ih =>
      rw [pow_succ]
      exact Submodule.mul_le.mpr fun _ ha _ hb => (Algebra.adjoin ℚ s).mul_mem (ih ha) (hU hb)
  · rw [← pow_add]
    exact deriv_power U hone hD _

section
variable {ι : Type} {t : ι → PowerSeries ℚ}

lemma value_zero (p : MvPolynomial ι ℚ) :
    constantCoeff (MvPolynomial.aeval t p) = p.eval (constantCoeff ∘ t) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.eval_X]; rfl

lemma value_mem (A : Subalgebra ℚ (PowerSeries ℚ)) (ht : ∀ i, t i ∈ A)
    (p : MvPolynomial ι ℚ) : MvPolynomial.aeval t p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact A.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact A.mul_mem hp (ht i)

lemma value_deriv_mem (A : Subalgebra ℚ (PowerSeries ℚ)) (ht : ∀ i, t i ∈ A)
    (hd : ∀ i, derivative ℚ (t i) ∈ A) (p : MvPolynomial ι ℚ) :
    derivative ℚ (MvPolynomial.aeval t p) ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]; exact zero_mem _
  | add p q hp hq => rw [map_add, map_add]; exact A.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact A.add_mem (A.mul_mem (value_mem A ht p) (hd i)) (A.mul_mem (ht i) hp)

lemma to_quadratic {n : ℕ} (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n+1)) ℚ)
    (hODE : IsSolutionOfAlgebraicODE n f g) (S : Subalgebra ℚ (PowerSeries ℚ))
    (hf : f ∈ S) (hx : X ∈ S)
    (hsd : ∀ x ∈ S, derivative ℚ x ∈ S) (hsi : ∀ x ∈ S, x⁻¹ ∈ S) :
    ∃ V : Submodule ℚ (PowerSeries ℚ), V.FG ∧ 1 ∈ V ∧ f ∈ V ∧
      (∀ y ∈ V, derivative ℚ y ∈ V * V) ∧
      ∀ y ∈ V, y ∈ S := by
  let pt : Fin (n+1) → PowerSeries ℚ := Fin.cases X (fun i : Fin n => (derivative ℚ)^[i.val] f)
  obtain ⟨p,q,_,hNZ,hq⟩ := hODE
  let Q := MvPolynomial.aeval pt q
  let P := MvPolynomial.aeval pt p
  have hQ : constantCoeff Q ≠ 0 := by unfold Q; rw [value_zero]; exact hNZ
  have hn : (derivative ℚ)^[n] f = P * Q⁻¹ := by
    change (derivative ℚ)^[n] f * Q = P at hq
    rw [← hq, mul_assoc, PowerSeries.mul_inv_cancel Q hQ, mul_one]
  let s : Set (PowerSeries ℚ) := insert f (insert 1 (insert Q⁻¹ (Set.range pt)))
  have hs : s.Finite := (((Set.finite_range pt).insert _).insert _).insert _
  have hs1 : 1 ∈ s := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  let A := Algebra.adjoin ℚ s
  have hpt (i) : pt i ∈ A := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_range_self i))))
  have hi : Q⁻¹ ∈ A := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hp : P ∈ A := value_mem A hpt p
  have hDpt : ∀ i, derivative ℚ (pt i) ∈ A := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [pt, Fin.cases_zero, derivative_X]; exact one_mem _
    · simp only [pt, Fin.cases_succ, ← Function.iterate_succ_apply']
      by_cases hj : j.val.succ = n
      · rw [hj, hn]; exact A.mul_mem hp hi
      · have hk : j.val + 1 < n := by omega
        simpa only [pt, Fin.cases_succ] using hpt (Fin.succ (⟨j.val+1,hk⟩ : Fin n))
  have hDi : derivative ℚ Q⁻¹ ∈ A := by
    rw [Derivation.leibniz_of_mul_eq_one _ (PowerSeries.inv_mul_cancel Q hQ), smul_eq_mul]
    exact A.mul_mem (A.neg_mem (A.pow_mem hi _)) (value_deriv_mem A hpt hDpt q)
  have hDf : derivative ℚ f ∈ A := by
    by_cases h : n = 0
    · have e : f = P * Q⁻¹ := by simpa only [h, Function.iterate_zero_apply] using hn
      rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact A.add_mem (A.mul_mem hp hDi) (A.mul_mem hi (value_deriv_mem A hpt hDpt p))
    · have h0 : 0 < n := Nat.pos_of_ne_zero h
      simpa only [pt, Fin.cases_succ, Function.iterate_zero_apply] using
        hDpt (Fin.succ (⟨0,h0⟩ : Fin n))
  have hDs : ∀ x ∈ s, derivative ℚ x ∈ A := by
    rintro x (rfl | rfl | rfl | ⟨i,rfl⟩)
    · exact hDf
    · simp
    · exact hDi
    · exact hDpt i
  obtain ⟨V,hV,hsub,hVA,hD⟩ := quadratic_space s hs hs1 hDs
  refine ⟨V,hV,hsub hs1,hsub (Set.mem_insert _ _),hD,?_⟩
  have hptS : ∀ i, pt i ∈ S := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · have hall (m : ℕ) : (derivative ℚ)^[m] f ∈ S := by
        induction m with
        | zero => exact hf
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact hsd _ ih
      simpa only [pt, Fin.cases_succ] using hall j.val
  have hAS : A ≤ S := by
    apply Algebra.adjoin_le
    rintro x (rfl | rfl | rfl | ⟨i,rfl⟩)
    · exact hf
    · exact one_mem _
    · exact hsi _ (value_mem S hptS q)
    · exact hptS i
  exact fun y hy => hAS (hVA hy)

end

lemma normalized_generators (V : Submodule ℚ (PowerSeries ℚ)) (hV : V.FG) (h1 : 1 ∈ V)
    (f : PowerSeries ℚ) (hf : f ∈ V) :
    ∃ T : Set (PowerSeries ℚ), T.Finite ∧ 1 ∈ T ∧ f + C (1 - constantCoeff f) ∈ T ∧
      (∀ x ∈ T, constantCoeff x = 1) ∧ span ℚ T = V := by
  obtain ⟨s,hs,hsV⟩ := Submodule.fg_def.mp hV
  let shift : PowerSeries ℚ → PowerSeries ℚ := fun x => x + C (1 - constantCoeff x)
  let T := insert 1 (shift '' (insert f s))
  have hC (c : ℚ) {U : Submodule ℚ (PowerSeries ℚ)} (hU : 1 ∈ U) : C c ∈ U := by
    simpa only [Algebra.smul_def, PowerSeries.algebraMap_eq, mul_one] using U.smul_mem c hU
  refine ⟨T, ((hs.insert f).image shift).insert _, Set.mem_insert _ _,
    Set.mem_insert_of_mem _ (Set.mem_image_of_mem shift (Set.mem_insert _ _)), ?_, ?_⟩
  · rintro x (rfl | ⟨y,_,rfl⟩)
    · simp
    · simp [shift]
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x (rfl | ⟨y,hy,rfl⟩)
      · exact h1
      · apply V.add_mem _ (hC _ h1)
        rcases hy with rfl | hy
        · exact hf
        · rw [← hsV]; exact subset_span hy
    · rw [← hsV]
      apply Submodule.span_le.mpr
      intro x hx
      have hm : shift x ∈ span ℚ T := subset_span
        (Set.mem_insert_of_mem _ (Set.mem_image_of_mem shift (Set.mem_insert_of_mem _ hx)))
      have hone : 1 ∈ span ℚ T := subset_span (Set.mem_insert _ _)
      change x ∈ span ℚ T; simpa only [shift, add_sub_cancel_right] using
        (span ℚ T).sub_mem hm (hC (1 - constantCoeff x) hone)

lemma mul_ratio {T : Set (PowerSeries ℚ)} {z : PowerSeries ℚ} (hz : z ∈ T)
    {p : PowerSeries ℚ} (hp : p ∈ span ℚ T * span ℚ T) :
    p * z⁻¹ ∈ span ℚ ((T * T) * ((fun x => x⁻¹) '' T)) := by
  rw [Submodule.span_mul_span] at hp
  rw [← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul hp (subset_span (Set.mem_image_of_mem _ hz))

lemma log_closed (T : Set (PowerSeries ℚ)) (h0 : ∀ x ∈ T, constantCoeff x = 1)
    (hd : ∀ x ∈ T, derivative ℚ x ∈ span ℚ T * span ℚ T) :
    let S := T * T * ((fun x => x⁻¹) '' T)
    ∀ w ∈ S, ∃ v ∈ span ℚ S, derivative ℚ w = w * v := by
  intro S w hw
  obtain ⟨u,hu,zi,hzi,rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hu
  obtain ⟨z,hz,rfl⟩ := hzi
  let D := derivative ℚ
  let L := fun t => D t * (t : PowerSeries ℚ)⁻¹
  have hunit (t) (ht : t ∈ T) : t * t⁻¹ = 1 := PowerSeries.mul_inv_cancel t (by simp [h0 t ht])
  have hD (t) (ht : t ∈ T) : t * L t = D t := by
    dsimp only [L]
    rw [mul_left_comm, hunit t ht, mul_one]
  have hi : D z⁻¹ = -(z⁻¹ * L z) := by
    rw [Derivation.leibniz_of_mul_eq_one _ (PowerSeries.inv_mul_cancel z (by simp [h0 z hz])),
      smul_eq_mul]
    dsimp only [L]
    ring
  have hmem (t) (ht : t ∈ T) : L t ∈ span ℚ S := mul_ratio ht (hd t ht)
  refine ⟨L x + L y - L z, (span ℚ S).sub_mem ((span ℚ S).add_mem
    (hmem x hx) (hmem y hy)) (hmem z hz), ?_⟩
  change D (x * y * z⁻¹) = _
  rw [D.leibniz, D.leibniz, hi, ← hD x hx, ← hD y hy]
  simp only [smul_eq_mul]
  ring

lemma normalized_system (V : Submodule ℚ (PowerSeries ℚ)) (hV : V.FG) (h1 : 1 ∈ V)
    (f : PowerSeries ℚ) (hf : f ∈ V) (hd : ∀ y ∈ V, derivative ℚ y ∈ V * V)
    (L : Subalgebra ℚ (PowerSeries ℚ)) (hl : ∀ x ∈ L, x⁻¹ ∈ L)
    (hg : ∀ y ∈ V, y ∈ L) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → PowerSeries ℚ) (B : ι → ι → ℚ),
      (∃ i, u i = f + C (1 - constantCoeff f)) ∧
      (∀ i, constantCoeff (u i) = 1) ∧
      (∀ i, derivative ℚ (u i) = u i * ∑ j, B i j • u j) ∧
      ∀ i, u i ∈ L := by
  classical
  obtain ⟨T,hT,hT1,hfT,h0,hspan⟩ := normalized_generators V hV h1 f hf
  let S := T * T * ((fun x => x⁻¹) '' T)
  have hsub (x) (hx : x ∈ T) : x ∈ V := hspan ▸ (show x ∈ span ℚ T from subset_span hx)
  have hfS : f + C (1 - constantCoeff f) ∈ S := by
    have h := Set.mul_mem_mul (Set.mul_mem_mul hfT hT1)
      (Set.mem_image_of_mem (fun x : PowerSeries ℚ => x⁻¹) hT1)
    simpa only [mul_one, inv_one] using h
  have hfin : S.Finite := (hT.mul hT).mul (hT.image _)
  let _ := hfin.fintype
  let u : S → PowerSeries ℚ := Subtype.val
  have hlog := log_closed T h0 (by rw [hspan]; exact fun x hx => hd x (hsub x hx))
  have hB (i : S) : ∃ b : S → ℚ, derivative ℚ (u i) = u i * ∑ j, b j • u j := by
    obtain ⟨v,hv,he⟩ := hlog (u i) i.property
    have hr : Set.range u = S := Subtype.range_val
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := u)).mp
      (show v ∈ span ℚ (Set.range u) by rw [hr]; exact hv)
    exact ⟨b, by rw [hb]; exact he⟩
  choose B hB' using hB
  refine ⟨S, inferInstance, u, B, ⟨⟨_,hfS⟩,rfl⟩, ?_, hB', ?_⟩
  · rintro ⟨w,hw⟩
    obtain ⟨p,hp,zi,hzi,rfl⟩ := Set.mem_mul.mp hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨z,hz,rfl⟩ := hzi
    simp [u, h0 x hx, h0 y hy, h0 z hz]
  · rintro ⟨w,hw⟩
    obtain ⟨p,hp,zi,hzi,rfl⟩ := Set.mem_mul.mp hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hp
    obtain ⟨z,hz,rfl⟩ := hzi
    exact L.mul_mem (L.mul_mem (hg _ (hsub _ hx)) (hg _ (hsub _ hy))) (hl _ (hg _ (hsub _ hz)))

lemma rescale_constant (r c : ℚ) : rescale r (C c) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split
  · subst n; simp
  · simp

section
variable {ι : Type} [Fintype ι]

lemma dilate_eq (r : ℚ) (u : ι → PowerSeries ℚ) (B : ι → ι → ℚ)
    (hB : ∀ i, derivative ℚ (u i) = u i * ∑ j, B i j • u j) (i : ι) :
    derivative ℚ (rescale r (u i)) =
      rescale r (u i) * ∑ j, (r * B i j) • rescale r (u j) := by
  have eq (f : PowerSeries ℚ) :
      derivative ℚ (rescale r f) = C r * rescale r (derivative ℚ f) := by
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]
    ring
  rw [eq, hB, map_mul, map_sum, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_eq, map_mul,
      rescale_constant, map_mul, mul_assoc]

lemma clear_matrix (B : ι → ι → ℚ) :
    ∃ (m : ℕ) (A : ι → ι → ℤ), 0 < m ∧ ∀ i j, (m : ℚ) * B i j = A i j := by
  classical
  let d := fun p : ι × ι => (B p.1 p.2).den
  let m := ∏ p, d p
  have hm : 0 < m := Finset.prod_pos fun _ _ => Rat.den_pos _
  have haux (i j : ι) : ∃ a : ℤ, (m : ℚ) * B i j = a := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,j))
    refine ⟨(k : ℤ) * (B i j).num, ?_⟩
    change m = (B i j).den * k at hk
    rw [hk, Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring
  choose A hA using haux
  exact ⟨m,A,hm,hA⟩

lemma integral_factorials (u : ι → PowerSeries ℚ) (A : ι → ι → ℤ)
    (h0 : ∀ i, constantCoeff (u i) = 1)
    (hA : ∀ i, derivative ℚ (u i) = u i * ∑ j, (A i j : ℚ) • u j) :
    ∀ i (n : ℕ), ∃ z : ℤ, (n.factorial : ℚ) * coeff n (u i) = z := by
  let S := Algebra.adjoin ℤ (Set.range u)
  have hu (i : ι) : u i ∈ S := Algebra.subset_adjoin (Set.mem_range_self _)
  have hd (f) (hf : f ∈ S) : derivative ℚ f ∈ S := by
    induction hf using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [hA]
      refine S.mul_mem (hu _) (S.sum_mem fun j _ => ?_)
      rw [Algebra.smul_def, map_intCast]
      exact S.mul_mem (S.intCast_mem _) (hu _)
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul a b ha hb hda hdb =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact S.add_mem (S.mul_mem ha hdb) (S.mul_mem hb hda)
  have hz (f) (hf : f ∈ S) : ∃ z : ℤ, constantCoeff f = z := by
    induction hf using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact ⟨1, by rw [h0, Int.cast_one]⟩
    | algebraMap r => exact ⟨r,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨k,hk⟩ := ha
      obtain ⟨l,hl⟩ := hb
      exact ⟨k+l,by rw [map_add,hk,hl,Int.cast_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨k,hk⟩ := ha
      obtain ⟨l,hl⟩ := hb
      exact ⟨k*l,by rw [map_mul,hk,hl,Int.cast_mul]⟩
  intro i n
  rw [← constantCoeff_iterate_derivative]
  apply hz
  induction n with
  | zero => exact hu _
  | succ n ih => rw [Function.iterate_succ_apply']; exact hd _ ih

end

section

variable {ι : Type} [Fintype ι]

lemma as_array (v : ι → PowerSeries ℚ) (A : ι → ι → ℤ)
    (h0 : ∀ i, constantCoeff (v i) = 1)
    (hD : ∀ i, derivative ℚ (v i) = v i * ∑ j, (A i j : ℚ) • v j) :
    ∃ a : ι → ℕ → ℤ, (∀ i, a i 0 = 1) ∧
    (∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2) ∧
    ∀ i n, (n.factorial : ℚ) * coeff n (v i) = a i n := by
  choose a ha using integral_factorials v A h0 hD
  refine ⟨a,?_,?_,ha⟩
  · intro i
    apply Int.cast_injective (α := ℚ)
    rw [← ha,coeff_zero_eq_constantCoeff,h0,Nat.factorial_zero,Nat.cast_one,mul_one,Int.cast_one]
  intro i n
  apply Int.cast_injective (α := ℚ)
  push_cast
  have he := congrArg (coeff n) (hD i)
  rw [coeff_derivative,coeff_mul] at he
  simp only [map_sum,coeff_smul,smul_eq_mul] at he
  simp only [← ha]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (n.factorial : ℚ),
    mul_assoc,mul_comm ((n : ℚ)+1),he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hn : t.1+t.2 = n := by simpa using ht
  rw [← hn,← Nat.add_choose_mul_factorial_mul_factorial,Nat.cast_mul,Nat.cast_mul,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

lemma den_iff (x : ℚ) (m : ℕ) (hm : m ≠ 0) :
    (∃ z : ℤ, (m : ℚ) * x = z) ↔ x.den ∣ m := by
  constructor
  · rintro ⟨z,hz⟩
    have e : x = Rat.divInt z (m : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast hm), mul_comm]
      exact hz
    rw [e]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ) * x.num, ?_⟩
    rw [Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring

lemma factorial_test (x : ℚ) (z : ℤ) (n p : ℕ) (hp : p.Prime)
    (hz : (n.factorial : ℚ) * x = z) :
    x.den.Coprime p ↔ (p : ℤ)^(n.factorial.factorization p) ∣ z := by
  let r := n.factorial.factorization p
  let d := n.factorial / p^r
  have hpd : p^r*d = n.factorial := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
  have hpr : (p:ℚ)^r ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hd : d ≠ 0 := right_ne_zero_of_mul (hpd ▸ Nat.factorial_ne_zero n)
  have hd' : d.Coprime p := (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero _)).symm
  have he : (p:ℚ)^r * (d*x) = z := by
    rw [← mul_assoc,← Nat.cast_pow,← Nat.cast_mul,hpd,hz]
  have e : x.den.Coprime p ↔ x.den ∣ d := by
    refine ⟨fun hc => (hc.pow_right r).dvd_of_dvd_mul_left ?_,
      fun h => hd'.coprime_dvd_left h⟩
    rw [hpd]
    exact (den_iff x _ (Nat.factorial_ne_zero _)).mp ⟨z,hz⟩
  rw [e,← den_iff x d hd]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,← hw]
    exact he.symm
  rintro ⟨w,hw⟩
  refine ⟨w,mul_left_cancel₀ hpr ?_⟩
  rw [he,hw,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

/-- For one prime the multiples suffice, at the full factorial precision. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ),
    (∀ i, a i 0 = 1) →
    (∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2) →
    ∀ p : ℕ, p.Prime →
    (∀ i (m : ℕ), (p : ℤ)^((p*m).factorial.factorization p) ∣ a i (p*m)) →
    ∀ i (n : ℕ), (p : ℤ)^(n.factorial.factorization p) ∣ a i n

/-- Uniformity for binomial convolutions. The premise tests only a fixed
multiple at a time, with a cutoff that may depend on that multiple. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ),
    (∀ i, a i 0 = 1) →
    (∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2) →
    (∀ m : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, (p : ℤ)^m ∣ a i (p*m)) →
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ i (m : ℕ), (p : ℤ)^((p*m).factorial.factorization p) ∣ a i (p*m)

lemma uniform_bound (x : ℕ → ℚ) (z : ℕ → ℤ)
    (hz : ∀ n, (n.factorial : ℚ)*x n = z n)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ n : ℕ, (p : ℤ)^(n.factorial.factorization p) ∣ z n) :
    ∃ d : ℕ, 0 < d ∧ ∀ n, ∃ b : ℤ, (d : ℚ)^n * x n = b := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  refine ⟨k.factorial,Nat.factorial_pos _,fun n => ?_⟩
  rw [← Nat.cast_pow,den_iff _ _ (pow_ne_zero n (Nat.factorial_ne_zero _))]
  apply (Nat.factorization_prime_le_iff_dvd (x n).den_ne_zero
    (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p hp
  by_cases he : k ≤ p
  · have hc := (factorial_test _ _ n p hp (hz n)).mpr (hk p he hp n)
    rw [Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc.symm)]
    exact Nat.zero_le _
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have hf := (den_iff _ _ (Nat.factorial_ne_zero n)).mp ⟨z n,hz n⟩
  calc
    (x n).den.factorization p ≤ n.factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (x n).den_ne_zero (Nat.factorial_ne_zero n)).mpr hf p
    _ ≤ n / (p - 1) := Nat.factorization_factorial_le_div_pred hp n
    _ ≤ n := Nat.div_le_self _ _
    _ ≤ n * k.factorial.factorization p := Nat.le_mul_of_pos_right _
      (hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos (by omega)))

lemma array_bound (h₁ : H1) (h₂ : H2) {ι : Type} [Fintype ι]
    (v : ι → PowerSeries ℚ) (A : ι → ι → ℤ)
    (h0 : ∀ i, constantCoeff (v i) = 1)
    (hD : ∀ i, derivative ℚ (v i) = v i * ∑ j, (A i j : ℚ) • v j)
    (hw : ∀ i (m : ℕ), ∀ᶠ p : ℕ in atTop, p.Prime → (coeff (p*m) (v i)).den.Coprime p)
    (i : ι) : ∃ d : ℕ, 0 < d ∧ ∀ n, ∃ b : ℤ, (d : ℚ)^n * coeff n (v i) = b := by
  obtain ⟨a,ha,hr,hz⟩ := as_array v A h0 hD
  have test (m : ℕ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j, (p : ℤ)^m ∣ a j (p*m) := by
    filter_upwards [eventually_gt_atTop m,eventually_all.mpr (fun j => hw j m)]
      with p hp hj
    intro hP j
    have h := (factorial_test _ _ _ _ hP (hz j (p*m))).mp (hj j hP)
    rwa [Nat.factorization_factorial_mul hP,Nat.factorization_factorial_eq_zero_of_lt hp,
      zero_add] at h
  apply uniform_bound _ (a i) (hz i)
  filter_upwards [h₂ ι A a ha hr test] with p hp
  exact fun hP => h₁ ι A a ha hr p hP (hp hP) i

lemma recover (u : PowerSeries ℚ) (c : ℚ) (m : ℕ) (hm : 0 < m)
    (h : ∃ d : ℕ, 0 < d ∧ ∀ n, ∃ b : ℤ, (d : ℚ)^n * coeff n (rescale (m : ℚ) (u + C c)) = b) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat u N := by
  obtain ⟨d,hd,hb⟩ := h
  let N := d*m*(constantCoeff u).den
  let S := ℤAdjoinInvNat N
  have hN : (N:ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero hd.ne' hm.ne') (constantCoeff u).den_ne_zero
  have hinv : 1/(N:ℚ) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hc : constantCoeff u ∈ S := by
    have he : constantCoeff u = (constantCoeff u).num * ((d*m:ℕ) : ℚ) * (1/N) := by
      rw [← mul_div_assoc,mul_one,eq_div_iff hN]
      unfold N
      rw [Nat.cast_mul, mul_left_comm, Rat.mul_den_eq_num, mul_comm]
    rw [he]
    exact S.mul_mem (S.mul_mem (S.intCast_mem _) (S.natCast_mem _)) hinv
  have hi : ((d:ℚ)*m)⁻¹ ∈ S := by
    have he : ((d:ℚ)*m)⁻¹ = ((constantCoeff u).den:ℚ) * (1/N) := by
      unfold N
      push_cast
      have := Nat.cast_ne_zero (R:=ℚ) |>.mpr (constantCoeff u).den_ne_zero
      field_simp
    rw [he]
    exact S.mul_mem (S.natCast_mem _) hinv
  refine ⟨N,fun n => ?_⟩
  by_cases hn : n = 0
  · simpa [hn,coeff_zero_eq_constantCoeff] using hc
  obtain ⟨b,hb⟩ := hb n
  rw [coeff_rescale,map_add,coeff_C,if_neg hn,add_zero,← mul_assoc,← mul_pow] at hb
  have he : coeff n u = (((d:ℚ)*m)⁻¹)^n * b := by
    rw [← hb,← mul_assoc,← mul_pow,inv_mul_cancel₀ (by positivity),one_pow,one_mul]
  rw [he]
  exact S.mul_mem (S.pow_mem hi _) (S.intCast_mem _)

theorem main : H1 → H2 → OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1.H2 := by
  intro h₁ h₂ n f g he ω hω h
  obtain ⟨R,hr⟩ := prime_algebras
  let W := fun f : PowerSeries ℚ =>
    ∀ M : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n ≤ M*p, coeff n f ∈ R p
  obtain ⟨S,hs⟩ := stable_space R hr W (fun _ => Iff.rfl)
  have hf : f ∈ S := (hs _).mpr (of_omega R hr W (fun _ => Iff.rfl) hω h)
  have hx : X ∈ S := by
    apply (hs _).mpr
    intro M
    apply Eventually.of_forall
    intro p _ j _
    rw [coeff_X]
    split <;> simp
  have hd : ∀ x ∈ S, derivative ℚ x ∈ S :=
    fun _ h => (hs _).mpr (regular_deriv R W (fun _ => Iff.rfl) ((hs _).mp h))
  have hi : ∀ x ∈ S, x⁻¹ ∈ S :=
    fun _ h => (hs _).mpr (regular_inv R hr W (fun _ => Iff.rfl) ((hs _).mp h))
  obtain ⟨V,hV,h1,hfV,hD,hVS⟩ := to_quadratic f g he S hf hx hd hi
  obtain ⟨ι,I,u,B,⟨i,hu⟩,h0,hB,hS⟩ := normalized_system V hV h1 f hfV hD S hi hVS
  obtain ⟨m,A,hm,heq⟩ := clear_matrix B
  let v := fun j => rescale (m : ℚ) (u j)
  have hv (j) : derivative ℚ (v j) = v j * ∑ k, (A j k : ℚ) • v k := by
    simpa only [v,heq] using dilate_eq (m : ℚ) u B hB j
  have hv0 (j) : constantCoeff (v j) = 1 := by
    simp only [v, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]
    simpa only [coeff_zero_eq_constantCoeff] using h0 j
  have hw (j) (k : ℕ) : ∀ᶠ p : ℕ in atTop,
      p.Prime → (coeff (p*k) (v j)).den.Coprime p := by
    filter_upwards [(hs _).mp (hS j) k] with p hp
    intro hP
    apply (hr _ _).mp
    unfold v
    rw [coeff_rescale]
    exact (R p).mul_mem ((R p).pow_mem ((R p).natCast_mem _) _) (hp hP _ (mul_comm p k).le)
  apply recover f (1 - constantCoeff f) m hm
  rw [← hu]
  exact array_bound h₁ h₂ v A hv0 hv hw i

end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R1_H2_R1
