import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_MvPowerSeries_isAdicComplete_maximalIdeal.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_MvPowerSeries_isRegular_C_cons_X.lean
-- Adapted from work copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A regular local base for auxiliary actions

A coefficient of total degree d in an element of the nth power of the
maximal ideal is divisible by the uniformiser to order at least n-d.
This gives completeness coefficient by coefficient. For regularity,
remove the variables one at a time and finish with the uniformiser.
-/

noncomputable section
universe u v


namespace CoefficientLimits

open MvPowerSeries IsLocalRing Finsupp

variable {σ : Type u} {R : Type v} [CommRing R]

private theorem smodEq_pow_smul_top_iff (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

private theorem maximalIdeal_eq_comap [IsLocalRing R] :
    maximalIdeal (MvPowerSeries σ R) = (maximalIdeal R).comap (constantCoeff (σ := σ) (R := R)) := by
  ext φ
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_iff_constantCoeff]

private def dropVar (i : σ) (φ : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun m => if m i = 0 then φ m else 0

private theorem coeff_dropVar (i : σ) (φ : MvPowerSeries σ R) (m : σ →₀ ℕ) :
    coeff m (dropVar i φ) = if m i = 0 then coeff m φ else 0 := rfl

private theorem mem_pow_span_X_of_coeff_eq_zero [Finite σ] (k : ℕ) (φ : MvPowerSeries σ R)
    (hφ : ∀ m : σ →₀ ℕ, m.degree < k → coeff m φ = 0) :
    φ ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ k := by
  classical
  haveI := Fintype.ofFinite σ
  set J : Ideal (MvPowerSeries σ R) := Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) with hJ
  induction k generalizing φ with
  | zero => simp
  | succ k ihk =>
    suffices h : ∀ (s : Finset σ) (ψ : MvPowerSeries σ R), (∀ m : σ →₀ ℕ, m.degree < k + 1 → coeff m ψ = 0) →
        (∀ m : σ →₀ ℕ, ¬ (m.support ⊆ s) → coeff m ψ = 0) → ψ ∈ J ^ (k + 1) by
      exact h Finset.univ φ hφ fun m hm => (hm (Finset.subset_univ _)).elim
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ψ h0 hs
      have : ψ = 0 := by
        ext m
        by_cases hm : m = 0
        · subst hm; rw [map_zero]; exact h0 0 (by simp)
        · rw [map_zero]
          refine hs m fun hsub => hm ?_
          ext j
          have : j ∉ m.support := fun hj => by simpa using hsub hj
          simpa [Finsupp.mem_support_iff] using this
      rw [this]; exact Ideal.zero_mem _
    | insert i s hi ih =>
      intro ψ h0 hs
      have hdiv : (X i : MvPowerSeries σ R) ∣ ψ - dropVar i ψ := by
        rw [X_dvd_iff]
        intro m hm
        rw [map_sub, coeff_dropVar, if_pos hm, sub_self]
      obtain ⟨q, hq⟩ := hdiv
      have hqk : ∀ m : σ →₀ ℕ, m.degree < k → coeff m q = 0 := by
        intro m hm
        have h1 : coeff (Finsupp.single i 1 + m) (X i * q) = coeff m q := by
          rw [X, coeff_add_monomial_mul, one_mul]
        have h2 : coeff (Finsupp.single i 1 + m) (ψ - dropVar i ψ) = 0 := by
          rw [map_sub, coeff_dropVar, if_neg (by simp), sub_zero]
          exact h0 _ (by rw [map_add, Finsupp.degree_single]; omega)
        rw [← h1, ← hq, h2]
      have hrest : dropVar i ψ ∈ J ^ (k + 1) := by
        refine ih _ ?_ ?_
        · intro m hm
          rw [coeff_dropVar]
          split_ifs
          · exact h0 m hm
          · rfl
        · intro m hm
          rw [coeff_dropVar]
          split_ifs with hmi
          · refine hs m fun hsub => hm fun j hj => ?_
            rcases Finset.mem_insert.mp (hsub hj) with rfl | h
            · exact absurd hmi (by simpa [Finsupp.mem_support_iff] using hj)
            · exact h
          · rfl
      have : ψ = dropVar i ψ + X i * q := by rw [← hq]; ring
      rw [this, pow_succ']
      exact Ideal.add_mem _ (pow_succ' J k ▸ hrest)
        (Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ihk q hqk))

private theorem sub_truncTotal_mem_pow_span_X [Finite σ] (k : ℕ) (φ : MvPowerSeries σ R) :
    φ - (truncTotal k φ : MvPolynomial σ R) ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ k := by
  refine mem_pow_span_X_of_coeff_eq_zero k _ fun m hm => ?_
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hm, sub_self]

section LocalCoeff

variable [IsLocalRing R]


private theorem coeff_mem_pow_of_mem_pow (n : ℕ) (x : MvPowerSeries σ R) (hx : x ∈ (maximalIdeal (MvPowerSeries σ R)) ^ n) (m : σ →₀ ℕ) :
    coeff m x ∈ (maximalIdeal R) ^ (n - m.degree) := by
  classical
  induction n generalizing x m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      rw [coeff_mul]
      refine Ideal.sum_mem _ fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← map_add, hp]
      by_cases hp2 : p.2 = 0
      ·
        have hp1 : p.1 = m := by simpa [hp2] using hp
        have hz0 : coeff p.2 z ∈ (maximalIdeal R) := by
          rw [hp2, coeff_zero_eq_constantCoeff_apply]
          rw [maximalIdeal_eq_comap, Ideal.mem_comap] at hz
          exact hz
        have hmem := Ideal.mul_mem_mul (ih y hy p.1) hz0
        rw [← pow_succ] at hmem
        rw [hp1] at hmem ⊢
        have hle : n + 1 - m.degree ≤ n - m.degree + 1 := by omega
        exact Ideal.pow_le_pow_right hle hmem
      ·
        have hp2' : 0 < p.2.degree := by
          rw [Nat.pos_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
          exact hp2
        have hmem := Ideal.mul_mem_right (coeff p.2 z) _ (ih y hy p.1)
        have hle : n + 1 - m.degree ≤ n - p.1.degree := by omega
        exact Ideal.pow_le_pow_right hle hmem
    · intro y z hy hz
      rw [map_add]
      exact Ideal.add_mem _ hy hz

private theorem C_mem_pow (k : ℕ) (c : R) (hc : c ∈ (maximalIdeal R) ^ k) : (C c : MvPowerSeries σ R) ∈ (maximalIdeal (MvPowerSeries σ R)) ^ k := by
  have h : ((maximalIdeal R)).map (C (σ := σ) (R := R)) ≤ (maximalIdeal (MvPowerSeries σ R)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, maximalIdeal_eq_comap, Ideal.mem_comap, constantCoeff_C]
    exact ha
  have := Ideal.pow_right_mono h k
  rw [← Ideal.map_pow] at this
  exact this (Ideal.mem_map_of_mem _ hc)

private theorem span_X_le : Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤ (maximalIdeal (MvPowerSeries σ R)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, maximalIdeal_eq_comap, Ideal.mem_comap, constantCoeff_X]
  exact Ideal.zero_mem _

variable [Finite σ]

private theorem monomial_one_mem_pow (m : σ →₀ ℕ) : (monomial m (1 : R) : MvPowerSeries σ R) ∈ (maximalIdeal (MvPowerSeries σ R)) ^ m.degree := by
  classical
  refine Ideal.pow_right_mono span_X_le m.degree (mem_pow_span_X_of_coeff_eq_zero _ _ fun m' hm' => ?_)
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact lt_irrefl _ hm'

private theorem monomial_mem_pow (n : ℕ) (m : σ →₀ ℕ) (c : R) (hc : c ∈ (maximalIdeal R) ^ (n - m.degree)) :
    (monomial m c : MvPowerSeries σ R) ∈ (maximalIdeal (MvPowerSeries σ R)) ^ n := by
  have : (monomial m c : MvPowerSeries σ R) = C c * monomial m 1 := by
    rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [this]
  have hmem := Ideal.mul_mem_mul (C_mem_pow _ c hc) (monomial_one_mem_pow (R := R) m)
  rw [← pow_add] at hmem
  have hle : n ≤ n - m.degree + m.degree := by omega
  exact Ideal.pow_le_pow_right hle hmem

private theorem mem_pow_of_coeff_mem_pow (n : ℕ) (x : MvPowerSeries σ R)
    (hx : ∀ m : σ →₀ ℕ, m.degree < n → coeff m x ∈ (maximalIdeal R) ^ (n - m.degree)) : x ∈ (maximalIdeal (MvPowerSeries σ R)) ^ n := by
  classical
  have hsplit : x = (truncTotal n x : MvPolynomial σ R) + (x - (truncTotal n x : MvPolynomial σ R)) := by ring
  rw [hsplit]
  refine Ideal.add_mem _ ?_ (Ideal.pow_right_mono span_X_le n (sub_truncTotal_mem_pow_span_X n x))
  have hcoe : ((truncTotal n x : MvPolynomial σ R) : MvPowerSeries σ R) =
      ∑ m ∈ (finite_of_degree_lt (σ := σ) n).toFinset, monomial m (coeff m x) := by
    rw [truncTotal, truncFinset_apply, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
  rw [hcoe]
  refine Ideal.sum_mem _ fun m hm => monomial_mem_pow n m _ (hx m ?_)
  simpa using hm

private theorem isAdicComplete_maximalIdeal [IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ R)) (MvPowerSeries σ R) := by
  haveI : IsHausdorff (maximalIdeal (MvPowerSeries σ R)) (MvPowerSeries σ R) := ⟨fun x hx => by
    ext m
    rw [map_zero]
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal R) R) (coeff m x) fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hk := hx (k + m.degree)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hk
    have := coeff_mem_pow_of_mem_pow (k + m.degree) x hk m
    rwa [show k + m.degree - m.degree = k by omega] at this⟩
  have hP : IsPrecomplete (maximalIdeal (MvPowerSeries σ R)) (MvPowerSeries σ R) := ⟨fun g hg => by
    have hgd : ∀ {k l : ℕ}, k ≤ l → g l - g k ∈ (maximalIdeal (MvPowerSeries σ R)) ^ k := fun h => by
      have := (smodEq_pow_smul_top_iff _ _ _ _).mp (hg h)
      rwa [← neg_sub, Ideal.neg_mem_iff] at this

    have hc : ∀ m : σ →₀ ℕ, ∃ c : R, ∀ k, coeff m (g (k + m.degree)) - c ∈ (maximalIdeal R) ^ k := by
      intro m
      obtain ⟨c, hc⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal R) R)
        (f := fun k => coeff m (g (k + m.degree))) (fun {k l} hkl => by
          rw [smodEq_pow_smul_top_iff, ← map_sub]
          have := coeff_mem_pow_of_mem_pow (k + m.degree) _
            (hgd (show k + m.degree ≤ l + m.degree by omega)) m
          rw [show k + m.degree - m.degree = k by omega] at this
          rwa [← neg_sub, map_neg, Ideal.neg_mem_iff])
      exact ⟨c, fun k => (smodEq_pow_smul_top_iff _ _ _ _).mp (hc k)⟩
    choose c hc using hc
    refine ⟨fun m => c m, fun n => ?_⟩
    refine (smodEq_pow_smul_top_iff (maximalIdeal (MvPowerSeries σ R)) n (g n) (fun m => c m)).mpr ?_
    refine mem_pow_of_coeff_mem_pow n _ fun m hm => ?_
    change coeff m (g n) - c m ∈ (maximalIdeal R) ^ (n - m.degree)
    have h := hc m (n - m.degree)
    rw [show n - m.degree + m.degree = n by omega] at h
    exact h⟩
  exact ⟨⟩

end LocalCoeff

end CoefficientLimits


namespace ParameterSequence



open MvPowerSeries

variable {σ : Type u} {R : Type v} [CommRing R]

private def vanishIdeal (S : Set σ) (𝔞 : Ideal R) : Ideal (MvPowerSeries σ R) where
  carrier := {φ | ∀ m : σ →₀ ℕ, (∀ j ∈ S, m j = 0) → coeff m φ ∈ 𝔞}
  zero_mem' := fun m _ => by simp
  add_mem' := fun {φ ψ} hφ hψ m hm => by
    rw [map_add]; exact 𝔞.add_mem (hφ m hm) (hψ m hm)
  smul_mem' := fun ψ φ hφ m hm => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine 𝔞.sum_mem fun p hp => 𝔞.mul_mem_left _ (hφ p.2 fun j hj => ?_)
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have : p.2 j ≤ m j := by rw [← h]; exact Nat.le_add_left _ _
    have hmj := hm j hj
    omega

private theorem X_mem_vanishIdeal {S : Set σ} (𝔞 : Ideal R) {j : σ} (hj : j ∈ S) :
    (X j : MvPowerSeries σ R) ∈ vanishIdeal S 𝔞 := by
  classical
  intro m hm
  rw [coeff_X, if_neg]
  · exact 𝔞.zero_mem
  · rintro rfl
    have := hm j hj
    simp at this

private theorem C_mem_vanishIdeal (S : Set σ) {𝔞 : Ideal R} {a : R} (ha : a ∈ 𝔞) :
    (C a : MvPowerSeries σ R) ∈ vanishIdeal S 𝔞 := by
  classical
  intro m _
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact 𝔞.zero_mem

private theorem map_C_sup_span_le_vanishIdeal (S : Set σ) (𝔞 : Ideal R) :
    𝔞.map (C : R →+* MvPowerSeries σ R) ⊔ Ideal.span ((X : σ → MvPowerSeries σ R) '' S) ≤
      vanishIdeal S 𝔞 := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact C_mem_vanishIdeal S ha
  · rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact X_mem_vanishIdeal 𝔞 hj

private theorem vanishIdeal_le_of_principal (S : Finset σ) (a : R) :
    vanishIdeal (↑S : Set σ) (Ideal.span {a}) ≤
      Ideal.span {(C a : MvPowerSeries σ R)} ⊔ Ideal.span ((X : σ → MvPowerSeries σ R) '' ↑S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro φ hφ

    have hdiv : ∀ m : σ →₀ ℕ, ∃ b : R, coeff m φ = a * b := fun m => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hφ m (by simp))
      exact ⟨b, by rw [← hb, mul_comm]⟩
    choose g hg using hdiv
    have hφeq : φ = C a * (show MvPowerSeries σ R from g) := by
      ext m
      rw [coeff_C_mul, hg m, coeff_apply]
    rw [hφeq]
    exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  | insert j S hjS ih =>
    intro φ hφ

    let h : MvPowerSeries σ R := fun m => if m j = 0 then φ m else 0
    have hcoeff : ∀ m : σ →₀ ℕ, coeff m h = if m j = 0 then coeff m φ else 0 := fun m => rfl
    have hX : (X j : MvPowerSeries σ R) ∣ φ - h := by
      rw [X_dvd_iff]
      intro m hm
      rw [map_sub, hcoeff, if_pos hm, sub_self]
    have hh : h ∈ vanishIdeal (↑S : Set σ) (Ideal.span {a}) := by
      intro m hm
      rw [hcoeff]
      split_ifs with hmj
      · exact hφ m (fun i hi => by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi
          · exact hmj
          · exact hm i (Finset.mem_coe.mpr hi))
      · exact Ideal.zero_mem _
    have hsub : Ideal.span ((X : σ → MvPowerSeries σ R) '' ↑S) ≤
        Ideal.span ((X : σ → MvPowerSeries σ R) '' ↑(insert j S)) :=
      Ideal.span_mono (Set.image_mono (by simp))
    have h1 : φ - h ∈ Ideal.span ((X : σ → MvPowerSeries σ R) '' ↑(insert j S)) := by
      obtain ⟨q, hq⟩ := hX
      rw [hq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, by simp, rfl⟩)
    have h2 := (sup_le_sup_left hsub _) (ih hh)
    have : φ = (φ - h) + h := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) h2

private theorem vanishIdeal_eq_of_principal (S : Finset σ) (a : R) :
    vanishIdeal (↑S : Set σ) (Ideal.span {a}) =
      Ideal.span {(C a : MvPowerSeries σ R)} ⊔ Ideal.span ((X : σ → MvPowerSeries σ R) '' ↑S) := by
  refine le_antisymm (vanishIdeal_le_of_principal S a) ?_
  have := map_C_sup_span_le_vanishIdeal (↑S : Set σ) (Ideal.span {a} : Ideal R)
  rwa [Ideal.map_span, Set.image_singleton] at this

private theorem vanishIdeal_bot_eq (S : Finset σ) :
    vanishIdeal (↑S : Set σ) (⊥ : Ideal R) = Ideal.span ((X : σ → MvPowerSeries σ R) '' ↑S) := by
  have h := vanishIdeal_eq_of_principal S (0 : R)
  rw [Ideal.span_singleton_eq_bot.mpr rfl] at h
  rw [h, map_zero, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]

private theorem mem_vanishIdeal_of_X_mul_mem {S : Set σ} {𝔞 : Ideal R} {i : σ} (hi : i ∉ S)
    {φ : MvPowerSeries σ R} (h : X i * φ ∈ vanishIdeal S 𝔞) : φ ∈ vanishIdeal S 𝔞 := by
  intro m hm
  have := h (Finsupp.single i 1 + m) fun j hj => by
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, hm j hj]
  rwa [X_def, coeff_add_monomial_mul, one_mul] at this

private theorem mem_vanishIdeal_of_C_mul_mem {S : Set σ} {a : R} (ha : a ∈ nonZeroDivisors R)
    {φ : MvPowerSeries σ R} (h : C a * φ ∈ vanishIdeal S (⊥ : Ideal R)) :
    φ ∈ vanishIdeal S (⊥ : Ideal R) := by
  intro m hm
  have := h m hm
  rw [coeff_C_mul, Ideal.mem_bot] at this
  exact Ideal.mem_bot.mpr ((mem_nonZeroDivisors_iff.mp ha).1 _ this)

private theorem setOf_mem_take_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ) :
    {x | x ∈ (List.ofFn f).take i} = f '' {j : Fin n | (j : ℕ) < i} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at hk
    exact ⟨⟨k, hk.2⟩, hk.1, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp; omega, by simp⟩

private theorem ofList_take_ofFn_X {n : ℕ} (i : ℕ) :
    Ideal.ofList ((List.ofFn (X : Fin n → MvPowerSeries (Fin n) R)).take i) =
      vanishIdeal (↑(Finset.univ.filter fun j : Fin n => (j : ℕ) < i) : Set (Fin n)) (⊥ : Ideal R) := by
  rw [vanishIdeal_bot_eq, Ideal.ofList, setOf_mem_take_ofFn, Finset.coe_filter]
  simp

private theorem ofList_ofFn_X {n : ℕ} :
    Ideal.ofList (List.ofFn (X : Fin n → MvPowerSeries (Fin n) R)) =
      vanishIdeal (Set.univ : Set (Fin n)) (⊥ : Ideal R) := by
  have h := ofList_take_ofFn_X (R := R) (n := n) n
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  congr 1
  ext j
  simp

private theorem ideal_smul_top_eq {A : Type*} [CommRing A] (I : Ideal A) :
    (I • ⊤ : Submodule A A) = I := by
  rw [smul_eq_mul, Ideal.mul_top]

private theorem isWeaklyRegular_X (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin n) R)
      (List.ofFn (X : Fin n → MvPowerSeries (Fin n) R)) := by
  refine ⟨fun i hi => ?_⟩
  rw [ofList_take_ofFn_X, ideal_smul_top_eq, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro φ hφ
  rw [List.getElem_ofFn, smul_eq_mul] at hφ
  refine mem_vanishIdeal_of_X_mul_mem ?_ hφ
  simp

private theorem isWeaklyRegular_X_append_C (n : ℕ) {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) :
    RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin n) R)
      (List.ofFn (X : Fin n → MvPowerSeries (Fin n) R) ++ [C ϖ]) := by
  rw [RingTheory.Sequence.isWeaklyRegular_append_iff]
  refine ⟨isWeaklyRegular_X n, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff, ofList_ofFn_X, ideal_smul_top_eq,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro φ hφ
  rw [smul_eq_mul] at hφ
  exact mem_vanishIdeal_of_C_mul_mem hϖ hφ

private theorem ofList_X_append_C (n : ℕ) (ϖ : R) :
    Ideal.ofList (List.ofFn (X : Fin n → MvPowerSeries (Fin n) R) ++ [C ϖ]) =
      vanishIdeal (Set.univ : Set (Fin n)) (Ideal.span {ϖ}) := by
  rw [Ideal.ofList_append, Ideal.ofList_singleton, ofList_ofFn_X, ← Finset.coe_univ,
    vanishIdeal_bot_eq, vanishIdeal_eq_of_principal, sup_comm]

private theorem isRegular_X_append_C (n : ℕ) {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R) (hu : ¬IsUnit ϖ) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin n) R)
      (List.ofFn (X : Fin n → MvPowerSeries (Fin n) R) ++ [C ϖ]) := by
  refine ⟨isWeaklyRegular_X_append_C n hϖ, ?_⟩
  rw [ofList_X_append_C, ideal_smul_top_eq]
  intro h
  have h1 : (1 : MvPowerSeries (Fin n) R) ∈ vanishIdeal (Set.univ : Set (Fin n)) (Ideal.span {ϖ}) := by
    rw [← h]; trivial
  have := h1 0 (by simp)
  rw [coeff_zero_one, Ideal.mem_span_singleton] at this
  exact hu (isUnit_of_dvd_one this)

private theorem ofList_X_append_C_eq_maximalIdeal [IsLocalRing R] (n : ℕ) {ϖ : R}
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) :
    Ideal.ofList (List.ofFn (X : Fin n → MvPowerSeries (Fin n) R) ++ [C ϖ]) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) R) := by
  apply le_antisymm
  · rw [Ideal.ofList, Ideal.span_le]
    intro x hx
    simp only [List.mem_append, List.mem_ofFn, List.mem_singleton, Set.mem_setOf_eq] at hx
    rcases hx with ⟨j, rfl⟩ | rfl
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff,
        constantCoeff_X]
      exact not_isUnit_zero
    · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff,
        constantCoeff_C]
      have : ϖ ∈ IsLocalRing.maximalIdeal R := hϖ ▸ Ideal.mem_span_singleton_self ϖ
      exact this
  · intro φ hφ
    rw [ofList_X_append_C]
    intro m hm
    have hm0 : m = 0 := by ext j; exact hm j trivial
    subst hm0
    rw [← hϖ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, coeff_zero_eq_constantCoeff]
    exact fun hc => hφ (isUnit_iff_constantCoeff.mpr hc)


end ParameterSequence

end

open IsLocalRing MvPowerSeries
open scoped Padic nonZeroDivisors

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro p _ g B
  have hp : (p : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p] :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hu : ¬ IsUnit (p : ℤ_[p]) := by
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hx := ParameterSequence.ofList_X_append_C_eq_maximalIdeal g
    (PadicInt.maximalIdeal_eq_span_p (p := p))
  have mem (b : B) : b ∈ maximalIdeal B ↔ constantCoeff b ∈ maximalIdeal ℤ_[p] := by
    simp only [mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr MvPowerSeries.isUnit_iff_constantCoeff
  have repr (b : B) : ∃ k : ℕ, k < p ∧ b - k ∈ maximalIdeal B := by
    obtain ⟨k, hk, hb⟩ := PadicInt.exists_mem_range (constantCoeff b)
    refine ⟨k, hk, (mem _).mpr ?_⟩
    rwa [map_sub, map_natCast]
  refine ⟨CoefficientLimits.isAdicComplete_maximalIdeal, ?_,
    ⟨_,ParameterSequence.isRegular_X_append_C g hp hu,hx⟩,?_,?_⟩
  · refine Finite.of_surjective (fun k : Fin p => IsLocalRing.residue B (k.val : B)) ?_
    intro y
    obtain ⟨b,rfl⟩ := IsLocalRing.residue_surjective (R := B) y
    obtain ⟨k,hk,hb⟩ := repr b
    refine ⟨⟨k,hk⟩,?_⟩
    change IsLocalRing.residue B (k : B) = IsLocalRing.residue B b
    rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hb
  · refine Eq.trans ?_ hx
    rw [Ideal.ofList]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_setOf_eq, List.mem_append,
      List.mem_ofFn, List.mem_singleton, map_natCast]
    tauto
  · intro b
    obtain ⟨k,_,hk⟩ := repr b
    exact ⟨k,hk⟩
