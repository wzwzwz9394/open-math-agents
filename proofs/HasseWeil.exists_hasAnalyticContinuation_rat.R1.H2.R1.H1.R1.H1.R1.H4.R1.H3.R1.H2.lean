import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-!
# Wiles numerical criterion (Lenstra complete intersection proof)

We prove `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2`:
for a discrete valuation ring `𝒪`, a local Noetherian `𝒪`-algebra `R`, a local finite free
`𝒪`-algebra `T`, and a surjective `𝒪`-algebra homomorphism `φ : R →ₐ[𝒪] T` compatible with
augmentations `πR : R →ₐ[𝒪] 𝒪` and `πT : T →ₐ[𝒪] 𝒪`, if the congruence ideal
`ηT = (ker πT).annihilator.map πT` is nonzero and
`Module.length 𝒪 (ker πR).Cotangent ≤ Module.length 𝒪 (𝒪 ⧸ ηT)`, then `φ` is injective.

Proof overview (completely elementary, no completeness or homological machinery required):
1. For any commutative ring `C`, `r : ℕ`, `N > 0`, and polynomials `q i ∈ C[X_0,...,X_{r-1}]`
   of total degree `< N`, the quotient `B = C[X_0,...,X_{r-1}] / (X_i^N - q_i)` is a free
   `C`-module of rank `N^r` with monomial basis `{X^α : α_i < N}` (proved by confluent
   total-degree reduction), and the top-degree coordinate `lam : B →ₗ[C] C` yields a
   Gorenstein `B`-module isomorphism `B ≃ₗ[B] (B →ₗ[C] C)` (proved by triangularity).
2. For any lower-triangular system `f_i = X_i^N + ϖ^{d_i} X_i - ∑_{j < i} c_{ij} X_j - g_i`
   with `g_i ∈ (X_0,...,X_{r-1})^2` and `N ≥ 2`, Cramer rule (`Matrix.adjugate_mul`) produces
   an element in `ann_B(ker π_B)` mapping to `ϖ^{∑ d_i}` under `π_B`.
3. Every finite-length `𝒪`-module `M` of length `L` admits a lower-triangular presentation with
   diagonal exponents summing to `L` (proved by induction on `L`).
4. For `T` finite free over `𝒪`, Noetherianness of the torsion submodule of
   `Hom_𝒪(ker πT, T) / im(mul)` gives an exponent `e` such that `v * ker πT ⊆ ϖ^{e+c} T`
   forces `πT v ∈ (ϖ^c) = ηT`.
5. For every `m ≥ e + 2c + 1`, working over `A = 𝒪 / (ϖ^m)` with the Artinian quotients
   `R_m = R / (ϖ^m R + I_R^{d*m})` and `T_m = T / ϖ^m T`, we lift a lower-triangular
   presentation of `I_{R_m}.Cotangent` to a surjection `B_m ↠ R_m ↠ T_m`, split off the local
   Gorenstein factor `B_0 = B_m / (1 - e_idem)` by Nakayama, and use the double-dual pairing
   on free `T_m` to force `ker(B_0 ↠ T_m) = ⊥`, hence `R_m ≃ T_m`.
6. Krull intersection theorem on the local Noetherian ring `R` yields `ker φ = ⊥`.
-/

namespace WilesNumericalCriterion

open IsLocalRing MvPolynomial
open scoped Classical BigOperators

section PolyQuotient

variable {C : Type*} [CommRing C]

private def monDeg {r : ℕ} (s : Fin r →₀ ℕ) : ℕ :=
  s.sum (fun _ k => k)

private lemma monDeg_zero {r : ℕ} : monDeg (0 : Fin r →₀ ℕ) = 0 := by
  simp [monDeg]

private lemma monDeg_single {r : ℕ} (i : Fin r) (k : ℕ) :
    monDeg (Finsupp.single i k) = k := by
  simp [monDeg]

private lemma monDeg_add {r : ℕ} (s t : Fin r →₀ ℕ) :
    monDeg (s + t) = monDeg s + monDeg t := by
  unfold monDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma monDeg_le_totalDegree {r : ℕ} {p : MvPolynomial (Fin r) C}
    {s : Fin r →₀ ℕ} (hs : s ∈ p.support) : monDeg s ≤ p.totalDegree := by
  exact MvPolynomial.le_totalDegree hs

private lemma monDeg_sub_single_add {r : ℕ} {s t : Fin r →₀ ℕ} {i : Fin r} {N : ℕ}
    (hsi : N ≤ s i) (ht : monDeg t < N) :
    monDeg (s - Finsupp.single i N + t) < monDeg s := by
  have hle : Finsupp.single i N ≤ s := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa using hsi
    · simp [Finsupp.single_eq_of_ne hji]
  have hcancel : s - Finsupp.single i N + Finsupp.single i N = s :=
    tsub_add_cancel_of_le hle
  have h1 : monDeg (s - Finsupp.single i N) + monDeg (Finsupp.single i N) = monDeg s := by
    rw [← monDeg_add, hcancel]
  rw [monDeg_single] at h1
  rw [monDeg_add]
  omega

private noncomputable def redAux {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C) :
    ℕ → (Fin r →₀ ℕ) → ((Fin r → Fin N) →₀ C)
  | 0, s =>
    if h : ∀ i, s i < N then Finsupp.single (fun i => ⟨s i, h i⟩) 1 else 0
  | d + 1, s =>
    if h : ∀ i, s i < N then
      Finsupp.single (fun i => ⟨s i, h i⟩) 1
    else
      let S := Finset.univ.filter (fun i : Fin r => N ≤ s i)
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hi⟩⟩
      let i := S.min' hS
      (q i).support.sum (fun t =>
        MvPolynomial.coeff t (q i) • redAux N q d (s - Finsupp.single i N + t))

private lemma redAux_of_lt {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (d : ℕ) (s : Fin r →₀ ℕ) (h : ∀ i, s i < N) :
    redAux N q d s = Finsupp.single (fun i => ⟨s i, h i⟩) 1 := by
  cases d <;> simp [redAux, h]

private lemma redAux_eq_of_le {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) :
    ∀ d₁ d₂ : ℕ, ∀ s : Fin r →₀ ℕ, monDeg s ≤ d₁ → monDeg s ≤ d₂ →
      redAux N q d₁ s = redAux N q d₂ s := by
  have hzero_case : ∀ d : ℕ, ∀ s : Fin r →₀ ℕ, monDeg s = 0 →
      redAux N q 0 s = redAux N q d s := by
    intro d s h0
    have hs0 : s = 0 := by
      ext i
      have hle : s i ≤ monDeg s := by
        unfold monDeg
        by_cases hi : i ∈ s.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      change s i = 0
      omega
    subst hs0
    have hlt : ∀ i : Fin r, (0 : Fin r →₀ ℕ) i < N := fun i => by
      have := hq i
      change 0 < N
      omega
    rw [redAux_of_lt N q 0 0 hlt, redAux_of_lt N q d 0 hlt]
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ s h1 _
    exact hzero_case d₂ s (Nat.eq_zero_of_le_zero h1)
  | succ d₁ ih =>
    intro d₂ s h1 h2
    cases d₂ with
    | zero => exact (hzero_case (d₁ + 1) s (Nat.eq_zero_of_le_zero h2)).symm
    | succ d₂ =>
      by_cases h : ∀ i, s i < N
      · rw [redAux_of_lt N q (d₁ + 1) s h, redAux_of_lt N q (d₂ + 1) s h]
      · simp only [redAux, dif_neg h]
        refine Finset.sum_congr rfl fun t ht => ?_
        congr 1
        have hS : (Finset.univ.filter (fun i : Fin r => N ≤ s i)).Nonempty := by
          obtain ⟨i, hi⟩ := not_forall.mp h
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hi⟩⟩
        set i := (Finset.univ.filter (fun i : Fin r => N ≤ s i)).min' hS
        have hsi : N ≤ s i := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
        have hlt := monDeg_sub_single_add hsi (lt_of_le_of_lt (monDeg_le_totalDegree ht) (hq i))
        exact ih d₂ _ (by omega) (by omega)

private noncomputable def redMon {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (s : Fin r →₀ ℕ) : (Fin r → Fin N) →₀ C :=
  redAux N q (monDeg s) s

private lemma redMon_eq_redAux {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) (d : ℕ) (s : Fin r →₀ ℕ) (hd : monDeg s ≤ d) :
    redMon N q s = redAux N q d s :=
  redAux_eq_of_le N q hq (monDeg s) d s le_rfl hd

private noncomputable def red {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C) :
    MvPolynomial (Fin r) C →ₗ[C] ((Fin r → Fin N) →₀ C) where
  toFun p := p.support.sum (fun s => MvPolynomial.coeff s p • redMon N q s)
  map_add' p₁ p₂ := by
    classical
    have hsub0 : (p₁ + p₂).support ⊆ p₁.support ∪ p₂.support := MvPolynomial.support_add
    have hA : (p₁ + p₂).support.sum (fun s => MvPolynomial.coeff s (p₁ + p₂) • redMon N q s) =
        (p₁.support ∪ p₂.support).sum (fun s => MvPolynomial.coeff s (p₁ + p₂) • redMon N q s) :=
      Finset.sum_subset hsub0 (fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs])
    have h1 : p₁.support.sum (fun s => MvPolynomial.coeff s p₁ • redMon N q s) =
        (p₁.support ∪ p₂.support).sum (fun s => MvPolynomial.coeff s p₁ • redMon N q s) :=
      Finset.sum_subset Finset.subset_union_left (fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs])
    have h2 : p₂.support.sum (fun s => MvPolynomial.coeff s p₂ • redMon N q s) =
        (p₁.support ∪ p₂.support).sum (fun s => MvPolynomial.coeff s p₂ • redMon N q s) :=
      Finset.sum_subset Finset.subset_union_right (fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs])
    rw [hA, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by rw [MvPolynomial.coeff_add, add_smul]
  map_smul' a p := by
    classical
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (a • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub (fun s _ hs => by
      simp [MvPolynomial.notMem_support_iff.mp hs])]
    refine Finset.sum_congr rfl fun s _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma red_monomial {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (s : Fin r →₀ ℕ) (a : C) :
    red N q (MvPolynomial.monomial s a) = a • redMon N q s := by
  by_cases ha : a = 0
  · subst ha; simp [red]
  · change (MvPolynomial.monomial s a).support.sum
        (fun t => MvPolynomial.coeff t (MvPolynomial.monomial s a) • redMon N q t) = _
    rw [MvPolynomial.support_monomial, if_neg ha, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma red_monomial_one {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (s : Fin r →₀ ℕ) :
    red N q (MvPolynomial.monomial s 1) = redMon N q s := by
  rw [red_monomial, one_smul]

private lemma red_monomial_mul {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (s : Fin r →₀ ℕ) (p : MvPolynomial (Fin r) C) :
    red N q (MvPolynomial.monomial s 1 * p) =
      p.support.sum (fun t => MvPolynomial.coeff t p • redMon N q (s + t)) := by
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MvPolynomial.monomial_mul, one_mul, red_monomial]

private lemma redMon_step {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) (s : Fin r →₀ ℕ) (h : ¬ ∀ i, s i < N) :
    let S := Finset.univ.filter (fun i : Fin r => N ≤ s i)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hi⟩⟩
    let i := S.min' hS
    redMon N q s = red N q (MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i) := by
  intro S hS i
  have hsi : N ≤ s i := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  rw [redMon_eq_redAux N q hq (monDeg s + 1) s (Nat.le_succ _)]
  simp only [redAux, dif_neg h]
  rw [red_monomial_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  congr 1
  have hlt := monDeg_sub_single_add hsi (lt_of_le_of_lt (monDeg_le_totalDegree ht) (hq i))
  exact (redMon_eq_redAux N q hq (monDeg s) _ (Nat.le_of_lt hlt)).symm

private lemma red_mul_sub_eq_zero {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) :
    ∀ d : ℕ, ∀ (j : Fin r) (γ : Fin r →₀ ℕ), monDeg γ + N ≤ d →
      red N q (MvPolynomial.monomial (γ + Finsupp.single j N) 1) =
        red N q (MvPolynomial.monomial γ 1 * q j) := by
  intro d
  induction d with
  | zero =>
    intro j γ hle
    exact (Nat.not_lt_zero _ (lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le (hq j) (by omega)))).elim
  | succ d ih =>
    intro j γ hle
    set s := γ + Finsupp.single j N
    have hsj : N ≤ s j := by simp [s]
    have hnot : ¬ ∀ i, s i < N := fun hall => not_lt_of_ge hsj (hall j)
    let S := Finset.univ.filter (fun i : Fin r => N ≤ s i)
    have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj⟩⟩
    let i := S.min' hS
    have hij : i ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj⟩)
    rw [red_monomial_one, redMon_step N q hq s hnot]
    change red N q (MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i) =
      red N q (MvPolynomial.monomial γ 1 * q j)
    by_cases heq : i = j
    · rw [heq]
      have hsub : s - Finsupp.single j N = γ := by simp [s]
      rw [hsub]
    · have hlt : i < j := lt_of_le_of_ne hij heq
      have hsi : N ≤ s i := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
      have hγi : N ≤ γ i := by
        have : s i = γ i := by simp [s, Finsupp.single_eq_of_ne (ne_of_lt hlt)]
        omega
      have hle_i : Finsupp.single i N ≤ γ := by
        intro k
        by_cases hki : k = i
        · subst hki; simpa using hγi
        · simp [Finsupp.single_eq_of_ne hki]
      set δ := γ - Finsupp.single i N
      have hγ_eq : γ = δ + Finsupp.single i N := (tsub_add_cancel_of_le hle_i).symm
      have hs_sub : s - Finsupp.single i N = δ + Finsupp.single j N := by
        ext k
        simp only [s, δ, Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
        by_cases hki : k = i
        · subst hki
          have hne : i ≠ j := ne_of_lt hlt
          simp [Finsupp.single_eq_of_ne hne]
        · by_cases hkj : k = j
          · subst hkj
            simp [Finsupp.single_eq_of_ne hki]
          · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]
      have hδ_deg : monDeg δ + N = monDeg γ := by
        rw [hγ_eq, monDeg_add, monDeg_single]
      rw [hs_sub, red_monomial_mul]
      have h1 : (q i).support.sum (fun t => MvPolynomial.coeff t (q i) •
            redMon N q (δ + Finsupp.single j N + t)) =
          red N q (MvPolynomial.monomial δ 1 * q j * q i) := by
        conv_rhs => rw [mul_assoc, (q i).as_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← red_monomial_one, show δ + Finsupp.single j N + t = (δ + t) + Finsupp.single j N by abel]
        have hdeg_t : monDeg (δ + t) + N ≤ d := by
          rw [monDeg_add]
          have := lt_of_le_of_lt (monDeg_le_totalDegree ht) (hq i)
          omega
        rw [ih j (δ + t) hdeg_t]
        have hmul : MvPolynomial.monomial δ 1 * (q j * MvPolynomial.monomial t (MvPolynomial.coeff t (q i))) =
            MvPolynomial.coeff t (q i) • (MvPolynomial.monomial (δ + t) 1 * q j) := by
          rw [mul_comm (q j), ← mul_assoc, MvPolynomial.monomial_mul, one_mul,
            ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmul, map_smul]
      rw [h1]
      rw [hγ_eq, red_monomial_mul]
      have h2 : (q j).support.sum (fun t => MvPolynomial.coeff t (q j) •
            redMon N q (δ + Finsupp.single i N + t)) =
          red N q (MvPolynomial.monomial δ 1 * q i * q j) := by
        conv_rhs => rw [mul_assoc, (q j).as_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← red_monomial_one, show δ + Finsupp.single i N + t = (δ + t) + Finsupp.single i N by abel]
        have hdeg_t : monDeg (δ + t) + N ≤ d := by
          rw [monDeg_add]
          have := lt_of_le_of_lt (monDeg_le_totalDegree ht) (hq j)
          omega
        rw [ih i (δ + t) hdeg_t]
        have hmul : MvPolynomial.monomial δ 1 * (q i * MvPolynomial.monomial t (MvPolynomial.coeff t (q j))) =
            MvPolynomial.coeff t (q j) • (MvPolynomial.monomial (δ + t) 1 * q i) := by
          rw [mul_comm (q i), ← mul_assoc, MvPolynomial.monomial_mul, one_mul,
            ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmul, map_smul]
      rw [h2, mul_assoc, mul_comm (q j) (q i), ← mul_assoc]

private lemma red_mul_gen {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) (p : MvPolynomial (Fin r) C) (j : Fin r) :
    red N q (p * (MvPolynomial.X j ^ N - q j)) = 0 := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun γ _ => ?_
  have hterm : MvPolynomial.monomial γ (MvPolynomial.coeff γ p) * (MvPolynomial.X j ^ N - q j) =
      MvPolynomial.coeff γ p • (MvPolynomial.monomial γ 1 * (MvPolynomial.X j ^ N - q j)) := by
    rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hterm, map_smul, mul_sub, map_sub, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, one_mul, red_mul_sub_eq_zero N q hq (monDeg γ + N) j γ le_rfl,
    sub_self, smul_zero]

private lemma red_vanishes_on_ideal {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N)
    (p : MvPolynomial (Fin r) C)
    (hp : p ∈ Ideal.span (Set.range (fun i => MvPolynomial.X i ^ N - q i))) :
    red N q p = 0 := by
  rw [Ideal.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c, rfl⟩ := hp
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact red_mul_gen N q hq (c j) j

private noncomputable def stdExp {r N : ℕ} (α : Fin r → Fin N) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α i).val)

private lemma stdExp_apply {r N : ℕ} (α : Fin r → Fin N) (i : Fin r) :
    stdExp α i = (α i).val := by
  simp [stdExp]

private lemma monDeg_stdExp {r N : ℕ} (α : Fin r → Fin N) :
    monDeg (stdExp α) = ∑ i : Fin r, (α i).val := by
  unfold monDeg
  rw [Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact stdExp_apply α i
  · intro _; rfl

private lemma redMon_stdExp {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (α : Fin r → Fin N) :
    redMon N q (stdExp α) = Finsupp.single α 1 := by
  unfold redMon
  have hlt : ∀ i, stdExp α i < N := fun i => by rw [stdExp_apply]; exact (α i).isLt
  rw [redAux_of_lt N q _ _ hlt]
  congr 1

private noncomputable def quotBasisEquiv {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) :
    (MvPolynomial (Fin r) C ⧸ Ideal.span (Set.range (fun i => MvPolynomial.X i ^ N - q i))) ≃ₗ[C]
      ((Fin r → Fin N) →₀ C) := by
  let I : Ideal (MvPolynomial (Fin r) C) :=
    Ideal.span (Set.range (fun i => MvPolynomial.X i ^ N - q i))
  let toF : (MvPolynomial (Fin r) C ⧸ I) →ₗ[C] ((Fin r → Fin N) →₀ C) :=
    Submodule.liftQ (I.restrictScalars C) (red N q) (fun p hp => red_vanishes_on_ideal N q hq p hp)
  let mkL : MvPolynomial (Fin r) C →ₗ[C] (MvPolynomial (Fin r) C ⧸ I) :=
    (I.restrictScalars C).mkQ
  let invF : ((Fin r → Fin N) →₀ C) →ₗ[C] (MvPolynomial (Fin r) C ⧸ I) :=
    Finsupp.linearCombination C (fun α => mkL (MvPolynomial.monomial (stdExp α) 1))
  have hleft : ∀ d : ℕ, ∀ s : Fin r →₀ ℕ, monDeg s ≤ d →
      invF (redMon N q s) = mkL (MvPolynomial.monomial s 1) := by
    intro d
    induction d with
    | zero =>
      intro s hs
      have hs0 : s = 0 := by
        ext i
        have hle : s i ≤ monDeg s := by
          unfold monDeg
          by_cases hi : i ∈ s.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          · simp [Finsupp.notMem_support_iff.mp hi]
        change s i = 0
        omega
      subst hs0
      have hlt : ∀ i : Fin r, (0 : Fin r →₀ ℕ) i < N := fun i => by
        have := hq i; change 0 < N; omega
      unfold redMon
      rw [redAux_of_lt N q _ _ hlt]
      simp only [invF, Finsupp.linearCombination_single, one_smul]
      have hstd : stdExp (fun i : Fin r => (⟨(0 : Fin r →₀ ℕ) i, hlt i⟩ : Fin N)) = 0 := by
        ext i; simp [stdExp]
      rw [hstd]
    | succ d ih =>
      intro s hs
      by_cases hlt : ∀ i, s i < N
      · unfold redMon
        rw [redAux_of_lt N q _ _ hlt]
        simp only [invF, Finsupp.linearCombination_single, one_smul]
        congr 2
        ext i
        simp [stdExp]
      · rw [redMon_step N q hq s hlt]
        let S := Finset.univ.filter (fun i : Fin r => N ≤ s i)
        have hS : S.Nonempty := by
          obtain ⟨i, hi⟩ := not_forall.mp hlt
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hi⟩⟩
        let i := S.min' hS
        have hsi : N ≤ s i := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
        rw [red_monomial_mul, map_sum]
        have hsum : (q i).support.sum (fun t => invF (MvPolynomial.coeff t (q i) •
              redMon N q (s - Finsupp.single i N + t))) =
            mkL (MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i) := by
          conv_rhs => rw [(q i).as_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [map_smul, ih _ (by
            have := monDeg_sub_single_add hsi (lt_of_le_of_lt (monDeg_le_totalDegree ht) (hq i))
            omega)]
          have hterm : MvPolynomial.monomial (s - Finsupp.single i N) 1 *
              MvPolynomial.monomial t (MvPolynomial.coeff t (q i)) =
              MvPolynomial.coeff t (q i) • MvPolynomial.monomial (s - Finsupp.single i N + t) 1 := by
            rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hterm, map_smul]
        rw [hsum]
        have hdiff : MvPolynomial.monomial s (1 : C) -
            MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i ∈ I := by
          have hle : Finsupp.single i N ≤ s := by
            intro j
            by_cases hji : j = i
            · subst hji; simpa using hsi
            · simp [Finsupp.single_eq_of_ne hji]
          have hrewrite : MvPolynomial.monomial s (1 : C) -
              MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i =
              MvPolynomial.monomial (s - Finsupp.single i N) 1 * (MvPolynomial.X i ^ N - q i) := by
            rw [mul_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
              tsub_add_cancel_of_le hle]
          rw [hrewrite]
          exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨i, rfl⟩)
        exact (Submodule.Quotient.eq (I.restrictScalars C)).mpr (by
          change MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i -
            MvPolynomial.monomial s (1 : C) ∈ I
          have hneg : MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i -
              MvPolynomial.monomial s (1 : C) =
              -(MvPolynomial.monomial s (1 : C) - MvPolynomial.monomial (s - Finsupp.single i N) 1 * q i) := by ring
          rw [hneg]
          exact I.neg_mem hdiff)
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply Finsupp.lhom_ext'
    intro α
    apply LinearMap.ext_ring
    change toF (invF (Finsupp.single α 1)) = Finsupp.single α 1
    simp only [invF, Finsupp.linearCombination_single, one_smul]
    change red N q (MvPolynomial.monomial (stdExp α) 1) = Finsupp.single α 1
    rw [red_monomial_one, redMon_stdExp]
  · apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change invF (red N q p) = mkL p
    conv_lhs => rw [p.as_sum, map_sum, map_sum]
    conv_rhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [red_monomial, map_smul, hleft (monDeg s) s le_rfl, ← map_smul,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma redAux_deg_bound {r : ℕ} (N : ℕ) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) :
    ∀ d : ℕ, ∀ s : Fin r →₀ ℕ, monDeg s ≤ d →
      ∀ α : Fin r → Fin N, redAux N q d s α ≠ 0 → ∑ i : Fin r, (α i).val ≤ monDeg s := by
  intro d
  induction d with
  | zero =>
    intro s hs α hne
    by_cases hlt : ∀ i, s i < N
    · rw [redAux_of_lt N q 0 s hlt] at hne
      have hα : α = fun i => ⟨s i, hlt i⟩ := by
        by_contra h
        rw [Finsupp.single_apply, if_neg (Ne.symm h)] at hne
        exact hne rfl
      rw [hα]
      have : (∑ i : Fin r, s i) = monDeg s := by
        unfold monDeg
        rw [Finsupp.sum_fintype]
        intro _; rfl
      exact le_of_eq this
    · simp [redAux, hlt] at hne
  | succ d ih =>
    intro s hs α hne
    by_cases hlt : ∀ i, s i < N
    · rw [redAux_of_lt N q (d + 1) s hlt] at hne
      have hα : α = fun i => ⟨s i, hlt i⟩ := by
        by_contra h
        rw [Finsupp.single_apply, if_neg (Ne.symm h)] at hne
        exact hne rfl
      rw [hα]
      have : (∑ i : Fin r, s i) = monDeg s := by
        unfold monDeg
        rw [Finsupp.sum_fintype]
        intro _; rfl
      exact le_of_eq this
    · simp only [redAux, dif_neg hlt, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hne
      obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hS : (Finset.univ.filter (fun i : Fin r => N ≤ s i)).Nonempty := by
        obtain ⟨i, hi⟩ := not_forall.mp hlt
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hi⟩⟩
      let i := (Finset.univ.filter (fun i : Fin r => N ≤ s i)).min' hS
      have hsi : N ≤ s i := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
      have hlt_deg := monDeg_sub_single_add hsi (lt_of_le_of_lt (monDeg_le_totalDegree ht) (hq i))
      have h1 := ih (s - Finsupp.single i N + t) (by omega) α (right_ne_zero_of_mul htne)
      exact le_trans h1 (le_of_lt hlt_deg)

private lemma redMon_top_of_le {r : ℕ} (N : ℕ) (hN : 0 < N) (q : Fin r → MvPolynomial (Fin r) C)
    (hq : ∀ i, (q i).totalDegree < N) (s : Fin r →₀ ℕ) (hs : monDeg s ≤ r * (N - 1)) :
    let top : Fin r → Fin N := fun _ => ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    redMon N q s top = if ∀ i, s i = N - 1 then 1 else 0 := by
  intro top
  have htop_deg : ∑ i : Fin r, (top i).val = r * (N - 1) := by
    simp [top]
  by_cases hlt : ∀ i, s i < N
  · unfold redMon
    rw [redAux_of_lt N q _ _ hlt]
    by_cases heq : ∀ i, s i = N - 1
    · rw [if_pos heq]
      have hfn : (fun i => ⟨s i, hlt i⟩) = top := by
        ext i; exact heq i
      rw [hfn, Finsupp.single_eq_same]
    · rw [if_neg heq]
      have hfn : (fun i => ⟨s i, hlt i⟩) ≠ top := fun h =>
        heq fun i => congrArg Fin.val (congrFun h i)
      exact Finsupp.single_eq_of_ne (Ne.symm hfn)
  · have hnot_all : ¬ ∀ i, s i = N - 1 := fun hall =>
      hlt fun i => by rw [hall i]; exact Nat.sub_lt hN Nat.one_pos
    rw [if_neg hnot_all]
    rw [redMon_eq_redAux N q hq (monDeg s + 1) s (Nat.le_succ _)]
    simp only [redAux, dif_neg hlt, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hS : (Finset.univ.filter (fun i : Fin r => N ≤ s i)).Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp hlt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hi⟩⟩
    let i := (Finset.univ.filter (fun i : Fin r => N ≤ s i)).min' hS
    have hsi : N ≤ s i := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
    have hlt_deg := monDeg_sub_single_add hsi (lt_of_le_of_lt (monDeg_le_totalDegree ht) (hq i))
    have hzero : redAux N q (monDeg s) (s - Finsupp.single i N + t) top = 0 := by
      by_contra hne
      have hbound := redAux_deg_bound N q hq (monDeg s) _ (Nat.le_of_lt hlt_deg) top hne
      omega
    rw [hzero, mul_zero]

private lemma quotGorensteinEquiv {r : ℕ} (N : ℕ) (hN : 0 < N)
    (q : Fin r → MvPolynomial (Fin r) C) (hq : ∀ i, (q i).totalDegree < N) :
    let B := MvPolynomial (Fin r) C ⧸ Ideal.span (Set.range (fun i => MvPolynomial.X i ^ N - q i))
    ∃ lam : B →ₗ[C] C,
      Function.Bijective (fun b : B => (lam.comp (LinearMap.mulLeft C b) : B →ₗ[C] C)) := by
  intro B
  let I : Ideal (MvPolynomial (Fin r) C) :=
    Ideal.span (Set.range (fun i => MvPolynomial.X i ^ N - q i))
  let eqv : B ≃ₗ[C] ((Fin r → Fin N) →₀ C) := quotBasisEquiv N q hq
  let top : Fin r → Fin N := fun _ => ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  let lam : B →ₗ[C] C := (Finsupp.lapply top).comp eqv.toLinearMap
  let e : (Fin r → Fin N) → B := fun α => eqv.symm (Finsupp.single α 1)
  let rev : (Fin r → Fin N) → (Fin r → Fin N) :=
    fun α i => ⟨N - 1 - (α i).val, by omega⟩
  let degα : (Fin r → Fin N) → ℕ := fun α => ∑ i : Fin r, (α i).val
  have he_mk : ∀ α, e α = Ideal.Quotient.mk I (MvPolynomial.monomial (stdExp α) 1) := by
    intro α
    apply eqv.injective
    simp only [e, LinearEquiv.apply_symm_apply]
    change Finsupp.single α 1 = red N q (MvPolynomial.monomial (stdExp α) 1)
    rw [red_monomial_one, redMon_stdExp]
  have hrev_deg : ∀ α, degα (rev α) + degα α = r * (N - 1) := by
    intro α
    simp only [degα, rev]
    rw [← Finset.sum_add_distrib]
    have : ∀ i : Fin r, N - 1 - (α i).val + (α i).val = N - 1 := fun i => by omega
    simp [this]
  have hlam_mul : ∀ α β : Fin r → Fin N, degα α + degα β ≤ r * (N - 1) →
      lam (e α * e β) = if β = rev α then 1 else 0 := by
    intro α β hle
    rw [he_mk, he_mk, ← map_mul, MvPolynomial.monomial_mul, one_mul]
    have hdeg : monDeg (stdExp α + stdExp β) ≤ r * (N - 1) := by
      rw [monDeg_add, monDeg_stdExp, monDeg_stdExp]; exact hle
    have hlam_eq : lam (Ideal.Quotient.mk I (MvPolynomial.monomial (stdExp α + stdExp β) 1)) =
        redMon N q (stdExp α + stdExp β) top := by
      change (red N q (MvPolynomial.monomial (stdExp α + stdExp β) 1)) top = _
      rw [red_monomial_one]
    rw [hlam_eq, redMon_top_of_le N hN q hq (stdExp α + stdExp β) hdeg]
    have hiff : (∀ i, (stdExp α + stdExp β) i = N - 1) ↔ β = rev α := by
      constructor
      · intro hall
        ext i
        have hi := hall i
        simp only [Finsupp.coe_add, Pi.add_apply, stdExp_apply] at hi
        simp only [rev]; omega
      · rintro rfl i
        simp only [Finsupp.coe_add, Pi.add_apply, stdExp_apply, rev]
        omega
    by_cases h : β = rev α
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hexpand : ∀ b : B, b = ∑ α : Fin r → Fin N, (eqv b α) • e α := by
    intro b
    have h1 : eqv b = ∑ α : Fin r → Fin N, (eqv b α) • Finsupp.single α (1 : C) := by
      ext β
      simp
    apply eqv.injective
    rw [map_sum]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [e]
  refine ⟨lam, ?_, ?_⟩
  · intro b₁ b₂ hEq
    suffices h : b₁ - b₂ = 0 from sub_eq_zero.mp h
    set b := b₁ - b₂
    have hzero : ∀ x : B, lam (b * x) = 0 := by
      intro x
      have := congrArg (fun (f : B →ₗ[C] C) => f x) hEq
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
      rw [sub_mul, map_sub, this, sub_self]
    by_contra hb
    have hne : eqv b ≠ 0 := fun h0 => hb (eqv.injective (h0.trans (map_zero eqv).symm))
    have hsupp : (eqv b).support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := Finset.exists_max_image (eqv b).support degα hsupp
    have hval := hzero (e (rev α₀))
    conv_lhs at hval => rw [hexpand b, Finset.sum_mul, map_sum]
    have hsum_eq : (∑ α : Fin r → Fin N, lam ((eqv b α • e α) * e (rev α₀))) = eqv b α₀ := by
      rw [Finset.sum_eq_single α₀]
      · rw [smul_mul_assoc, map_smul, hlam_mul α₀ (rev α₀) (by have := hrev_deg α₀; omega),
          if_pos rfl, smul_eq_mul, mul_one]
      · intro α _ hne_α
        by_cases hα_s : α ∈ (eqv b).support
        · have hle : degα α + degα (rev α₀) ≤ r * (N - 1) := by
            have := hα₀_max α hα_s
            have := hrev_deg α₀
            omega
          rw [smul_mul_assoc, map_smul, hlam_mul α (rev α₀) hle]
          have hne_rev : rev α₀ ≠ rev α := fun h => hne_α (by
            ext i
            have := congrArg Fin.val (congrFun h i)
            simp only [rev] at this
            omega)
          rw [if_neg hne_rev, smul_zero]
        · rw [Finsupp.notMem_support_iff.mp hα_s, zero_smul, zero_mul, map_zero]
      · intro h; exact (h (Finset.mem_univ α₀)).elim
    rw [hsum_eq] at hval
    exact (Finsupp.mem_support_iff.mp hα₀_mem) hval
  · intro g
    have hind : ∀ k : ℕ, ∃ b : B, ∀ γ : Fin r → Fin N, degα γ < k →
        lam (b * e γ) = g (e γ) := by
      intro k
      induction k with
      | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ k ih =>
        obtain ⟨b, hb⟩ := ih
        let S := Finset.univ.filter (fun β : Fin r → Fin N => degα β = k)
        let δ : B := ∑ β ∈ S, (g (e β) - lam (b * e β)) • e (rev β)
        refine ⟨b + δ, fun γ hγ => ?_⟩
        rw [add_mul, map_add]
        have hδ_val : lam (δ * e γ) =
            if degα γ = k then g (e γ) - lam (b * e γ) else 0 := by
          have hδ_sum : lam (δ * e γ) =
              ∑ β ∈ S, (g (e β) - lam (b * e β)) * lam (e (rev β) * e γ) := by
            have hmul : δ * e γ =
                ∑ β ∈ S, ((g (e β) - lam (b * e β)) • e (rev β)) * e γ :=
              Finset.sum_mul S _ (e γ)
            rw [hmul, map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [smul_mul_assoc, map_smul, smul_eq_mul]
          rw [hδ_sum]
          by_cases hgk : degα γ = k
          · rw [if_pos hgk]
            rw [Finset.sum_eq_single γ]
            · rw [hlam_mul (rev γ) γ (by have := hrev_deg γ; omega)]
              have hrev2 : γ = rev (rev γ) := by
                ext i; simp only [rev]; omega
              rw [if_pos hrev2, mul_one]
            · intro β hβ hne_β
              have hβk : degα β = k := (Finset.mem_filter.mp hβ).2
              have hle : degα (rev β) + degα γ ≤ r * (N - 1) := by
                have := hrev_deg β; omega
              rw [hlam_mul (rev β) γ hle]
              have hne_rev : γ ≠ rev (rev β) := fun h => hne_β (by
                ext i
                have hval_i := congrArg (fun f : Fin r → Fin N => (f i).val) h
                simp only [rev] at hval_i
                omega)
              rw [if_neg hne_rev, mul_zero]
            · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hgk⟩)).elim
          · rw [if_neg hgk]
            refine Finset.sum_eq_zero fun β hβ => ?_
            have hβk : degα β = k := (Finset.mem_filter.mp hβ).2
            have hle : degα (rev β) + degα γ ≤ r * (N - 1) := by
              have := hrev_deg β; omega
            rw [hlam_mul (rev β) γ hle]
            have hne_rev : γ ≠ rev (rev β) := by
              intro h
              have hdeg_eq : degα γ = degα (rev (rev β)) := congrArg degα h
              have hrr : degα (rev (rev β)) = degα β := by
                have h1 := hrev_deg β
                have h2 := hrev_deg (rev β)
                omega
              omega
            rw [if_neg hne_rev, mul_zero]
        rw [hδ_val]
        by_cases hgk : degα γ = k
        · rw [if_pos hgk]; ring
        · rw [if_neg hgk, add_zero]; exact hb γ (by omega)
    obtain ⟨b, hb⟩ := hind (r * (N - 1) + 1)
    refine ⟨b, ?_⟩
    apply LinearMap.ext
    intro x
    rw [hexpand x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have hlt : degα γ < r * (N - 1) + 1 := by
      have : degα γ ≤ r * (N - 1) := by
        calc degα γ = ∑ i : Fin r, (γ i).val := rfl
          _ ≤ ∑ _i : Fin r, (N - 1) := Finset.sum_le_sum fun i _ => by omega
          _ = r * (N - 1) := by simp
      omega
    exact hb γ hlt

end PolyQuotient

section CramerBound

variable {C : Type*} [CommRing C]

private lemma split_deg_ge_two {r : ℕ} (g : MvPolynomial (Fin r) C)
    (hg : ∀ s ∈ g.support, 2 ≤ monDeg s) :
    ∃ b : Fin r → MvPolynomial (Fin r) C,
      g = ∑ j : Fin r, b j * MvPolynomial.X j ∧
      ∀ j : Fin r, MvPolynomial.constantCoeff (b j) = 0 := by
  let b : Fin r → MvPolynomial (Fin r) C := fun j =>
    (g.support.filter (fun s => ∃ h : s.support.Nonempty, s.support.min' h = j)).sum
      (fun s => MvPolynomial.monomial (s - Finsupp.single j 1) (MvPolynomial.coeff s g))
  refine ⟨b, ?_, ?_⟩
  · have hmem : ∀ s ∈ g.support, s.support.Nonempty := by
      intro s hs
      have h2 := hg s hs
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : monDeg s = 0 := by
        unfold monDeg; simp [Finsupp.sum, hempty]
      omega
    conv_lhs => rw [g.as_sum]
    have hpart : ∀ j : Fin r, b j * MvPolynomial.X j =
        (g.support.filter (fun s => ∃ h : s.support.Nonempty, s.support.min' h = j)).sum
          (fun s => MvPolynomial.monomial s (MvPolynomial.coeff s g)) := by
      intro j
      simp only [b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨_, hne, hmin⟩ := Finset.mem_filter.mp hs
      have hj_mem : j ∈ s.support := hmin ▸ Finset.min'_mem _ hne
      have hsj : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_mem)
      have hle : Finsupp.single j 1 ≤ s := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simpa using hsj
        · simp [Finsupp.single_eq_of_ne hkj]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le hle]
    simp_rw [hpart]
    symm
    by_cases hr : 0 < r
    · let f : (Fin r →₀ ℕ) → Fin r := fun s =>
        if h : s.support.Nonempty then s.support.min' h else ⟨0, hr⟩
      have hfilt : ∀ j : Fin r,
          g.support.filter (fun s => ∃ h : s.support.Nonempty, s.support.min' h = j) =
          g.support.filter (fun s => f s = j) := by
        intro j
        ext s
        simp only [Finset.mem_filter, f]
        constructor
        · rintro ⟨hs, hne, hmin⟩
          exact ⟨hs, by rw [dif_pos hne]; exact hmin⟩
        · rintro ⟨hs, hfeq⟩
          have hne := hmem s hs
          rw [dif_pos hne] at hfeq
          exact ⟨hs, hne, hfeq⟩
      simp_rw [hfilt]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
      subst hr0
      have hg_empty : g.support = ∅ := by
        ext s
        simp only [Finset.notMem_empty, iff_false]
        intro hs
        obtain ⟨i, _⟩ := hmem s hs
        exact Fin.elim0 i
      simp [hg_empty]
  · intro j
    simp only [b, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨hsg, hne, hmin⟩ := Finset.mem_filter.mp hs
    have h2 := hg s hsg
    have hj_mem : j ∈ s.support := hmin ▸ Finset.min'_mem _ hne
    have hsj : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_mem)
    have hle : Finsupp.single j 1 ≤ s := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simpa using hsj
      · simp [Finsupp.single_eq_of_ne hkj]
    have hpos : 0 < monDeg (s - Finsupp.single j 1) := by
      have h1 : monDeg (s - Finsupp.single j 1) + monDeg (Finsupp.single j 1) = monDeg s := by
        rw [← monDeg_add, tsub_add_cancel_of_le hle]
      rw [monDeg_single] at h1
      omega
    have hne0 : s - Finsupp.single j 1 ≠ 0 := fun h0 => by
      rw [h0, monDeg_zero] at hpos; exact Nat.lt_irrefl 0 hpos
    rw [MvPolynomial.constantCoeff_monomial, if_neg hne0]

private lemma cramer_annihilator_mem {r : ℕ} (N : ℕ) (hN : 2 ≤ N)
    (a : Fin r → C) (c : Fin r → Fin r → C) (g : Fin r → MvPolynomial (Fin r) C)
    (hg : ∀ i, ∀ s ∈ (g i).support, 2 ≤ monDeg s) :
    let f : Fin r → MvPolynomial (Fin r) C := fun i =>
      MvPolynomial.X i ^ N - (MvPolynomial.C (- a i) * MvPolynomial.X i +
        (∑ j : Fin r, if j < i then MvPolynomial.C (c i j) * MvPolynomial.X j else 0) + g i)
    let I : Ideal (MvPolynomial (Fin r) C) := Ideal.span (Set.range f)
    let B := MvPolynomial (Fin r) C ⧸ I
    let πB : B →ₐ[C] C := Ideal.Quotient.liftₐ I (MvPolynomial.aeval (0 : Fin r → C)) (by
      intro p hp
      refine Submodule.span_induction ?_ (map_zero _)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun u x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
      rintro _ ⟨i, rfl⟩
      have hgi0 : MvPolynomial.aeval (0 : Fin r → C) (g i) = 0 := by
        rw [MvPolynomial.aeval_zero]
        by_contra hne
        have hmem : (0 : Fin r →₀ ℕ) ∈ (g i).support :=
          MvPolynomial.mem_support_iff.mpr (by simpa [MvPolynomial.constantCoeff_eq] using hne)
        have := hg i 0 hmem
        rw [monDeg_zero] at this
        omega
      have hN0 : N ≠ 0 := by omega
      have hsum0 : MvPolynomial.aeval (0 : Fin r → C)
          (∑ j : Fin r, if j < i then MvPolynomial.C (c i j) * MvPolynomial.X j else 0) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs <;> simp
      simp only [f, map_sub, map_add, map_pow, map_mul, MvPolynomial.aeval_X, Pi.zero_apply,
        zero_pow hN0, mul_zero, add_zero, hsum0, hgi0, sub_self])
    ∃ detB : B, detB ∈ (RingHom.ker πB.toRingHom).annihilator ∧ πB detB = ∏ i : Fin r, a i := by
  intro f I B πB
  have hsplit : ∀ i : Fin r, ∃ b : Fin r → MvPolynomial (Fin r) C,
      g i = ∑ j : Fin r, b j * MvPolynomial.X j ∧
      ∀ j : Fin r, MvPolynomial.constantCoeff (b j) = 0 :=
    fun i => split_deg_ge_two (g i) (hg i)
  choose b hb_sum hb_const using hsplit
  let mk : MvPolynomial (Fin r) C →+* B := Ideal.Quotient.mk I
  let M : Matrix (Fin r) (Fin r) B := Matrix.of fun i j =>
    mk ((if i = j then MvPolynomial.X i ^ (N - 1) + MvPolynomial.C (a i)
      else if j < i then - MvPolynomial.C (c i j) else 0) - b i j)
  let xvec : Fin r → B := fun j => mk (MvPolynomial.X j)
  have hmul : M.mulVec xvec = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply, xvec]
    have hrow : ∑ j : Fin r, mk ((if i = j then MvPolynomial.X i ^ (N - 1) + MvPolynomial.C (a i)
        else if j < i then - MvPolynomial.C (c i j) else 0) - b i j) * mk (MvPolynomial.X j) =
        mk (f i) := by
      simp_rw [← map_mul, ← map_sum]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, ← hb_sum i]
      have h1 : (∑ j : Fin r, (if i = j then MvPolynomial.X i ^ (N - 1) + MvPolynomial.C (a i)
          else if j < i then - MvPolynomial.C (c i j) else 0) * MvPolynomial.X j) =
          MvPolynomial.X i ^ N + MvPolynomial.C (a i) * MvPolynomial.X i -
            ∑ j : Fin r, if j < i then MvPolynomial.C (c i j) * MvPolynomial.X j else 0 := by
        have hterm : ∀ j : Fin r,
            (if i = j then MvPolynomial.X i ^ (N - 1) + MvPolynomial.C (a i)
              else if j < i then - MvPolynomial.C (c i j) else 0) * MvPolynomial.X j =
            (if i = j then MvPolynomial.X i ^ N + MvPolynomial.C (a i) * MvPolynomial.X i else 0) -
              (if j < i then MvPolynomial.C (c i j) * MvPolynomial.X j else 0) := by
          intro j
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, if_pos rfl, if_neg (lt_irrefl i), sub_zero, add_mul,
              ← pow_succ, Nat.sub_add_cancel (by omega)]
          · rw [if_neg hij, if_neg hij, zero_sub]
            by_cases hlt : j < i
            · rw [if_pos hlt, if_pos hlt, neg_mul]
            · rw [if_neg hlt, if_neg hlt, zero_mul, neg_zero]
        simp_rw [hterm, Finset.sum_sub_distrib]
        congr 1
        simp
      rw [h1]
      simp only [f, MvPolynomial.C_neg]
      ring
    rw [hrow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hdet_mul : ∀ j : Fin r, M.det * xvec j = 0 := by
    have h1 : (M.adjugate * M).mulVec xvec = 0 := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul] at h1
    intro j
    have h2 : (M.det • (1 : Matrix (Fin r) (Fin r) B)).mulVec xvec j = 0 := congrFun h1 j
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using h2
  have hπB_mk : ∀ p : MvPolynomial (Fin r) C, πB.toRingHom (mk p) = MvPolynomial.constantCoeff p := by
    intro p
    change MvPolynomial.aeval (0 : Fin r → C) p = MvPolynomial.constantCoeff p
    exact MvPolynomial.aeval_zero p
  have hker_eq : RingHom.ker πB.toRingHom ≤ Ideal.span (Set.range xvec) := by
    intro y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hp0 : MvPolynomial.constantCoeff p = 0 := by
      rw [← hπB_mk p]
      exact hy
    have hp_mem : p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) C)) := by
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun s hs => ?_
      have hsne : s ≠ 0 := by
        rintro rfl
        have : MvPolynomial.coeff 0 p ≠ 0 := MvPolynomial.mem_support_iff.mp hs
        rw [← MvPolynomial.constantCoeff_eq] at this
        exact this hp0
      have hsupp : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hsne
      obtain ⟨j, hj⟩ := hsupp
      have hsj : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have hle : Finsupp.single j 1 ≤ s := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simpa using hsj
        · simp [Finsupp.single_eq_of_ne hkj]
      have hrew : MvPolynomial.monomial s (MvPolynomial.coeff s p) =
          MvPolynomial.monomial (s - Finsupp.single j 1) (MvPolynomial.coeff s p) *
            MvPolynomial.X j := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, tsub_add_cancel_of_le hle]
      rw [hrew]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [map_add]; exact Ideal.add_mem _ hu hv)
      (fun u v _ hv => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hv) hp_mem
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, rfl⟩
  refine ⟨M.det, ?_, ?_⟩
  · rw [Submodule.mem_annihilator]
    intro y hy
    have hy' : y ∈ Ideal.span (Set.range xvec) := hker_eq hy
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [smul_add, hu, hv, add_zero])
      (fun u v _ hv => by
        change M.det * (u * v) = 0
        rw [mul_left_comm, show M.det * v = 0 from hv, mul_zero]) hy'
    rintro _ ⟨j, rfl⟩
    exact hdet_mul j
  · have hmap_det : πB M.det = (M.map πB.toRingHom).det :=
      RingHom.map_det πB.toRingHom M
    rw [hmap_det]
    have htri : (M.map πB.toRingHom).BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      simp only [Matrix.map_apply, M, Matrix.of_apply]
      have hne : i ≠ j := ne_of_lt hlt
      have hnotlt : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp only [if_neg hne, if_neg hnotlt, zero_sub, map_neg]
      have hbj : πB.toRingHom (mk (b i j)) = 0 := by
        rw [hπB_mk]; exact hb_const i j
      rw [hbj, neg_zero]
    rw [Matrix.det_of_isLowerTriangular (M.map πB.toRingHom) htri]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.map_apply, M, Matrix.of_apply, ↓reduceIte, map_sub]
    have hbi : πB.toRingHom (mk (b i i)) = 0 := by
      rw [hπB_mk]; exact hb_const i i
    have hN1 : N - 1 ≠ 0 := by omega
    have hX : πB.toRingHom (mk (MvPolynomial.X i ^ (N - 1) + MvPolynomial.C (a i))) = a i := by
      change MvPolynomial.aeval (0 : Fin r → C) (MvPolynomial.X i ^ (N - 1) + MvPolynomial.C (a i)) = a i
      simp [hN1]
    rw [hX, hbi, sub_zero]

end CramerBound

section DVRModules

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

private lemma length_quotient_span_pow {ϖ : 𝒪} (hϖ : Irreducible ϖ) (c : ℕ) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ c}) = c := by
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal 𝒪 c

private lemma exists_lowerTriangular_presentation {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ∀ L : ℕ, ∀ (M : Type*) [AddCommGroup M] [Module 𝒪 M],
      Module.length 𝒪 M = (L : ℕ∞) →
      ∃ (r : ℕ) (x : Fin r → M) (d : Fin r → ℕ) (c : Fin r → Fin r → 𝒪),
        Submodule.span 𝒪 (Set.range x) = ⊤ ∧
        (∀ i : Fin r, (ϖ ^ d i) • x i = ∑ j : Fin r, if j < i then c i j • x j else 0) ∧
        ∑ i : Fin r, d i = L := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro M _ _ hlen
    by_cases hL0 : L = 0
    · subst hL0
      have hsub : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using hlen)
      refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i, by simp⟩
      ext m
      simp [Subsingleton.elim m 0]
    · have hpos : 0 < Module.length 𝒪 M := by
        rw [hlen]
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
      have hnt : Nontrivial M := Module.length_pos_iff.mp hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : M)
      let N : Submodule 𝒪 M := Submodule.span 𝒪 {v}
      let f : 𝒪 →ₗ[𝒪] N :=
        (LinearMap.toSpanSingleton 𝒪 M v).codRestrict N (fun a => Submodule.smul_mem _ a (Submodule.subset_span rfl))
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        rw [Submodule.mem_span_singleton] at hy
        obtain ⟨a, rfl⟩ := hy
        exact ⟨a, rfl⟩
      let kerf : Ideal 𝒪 := LinearMap.ker f
      have hker_ne_top : kerf ≠ ⊤ := by
        intro htop
        have h1 : (1 : 𝒪) ∈ kerf := htop ▸ Submodule.mem_top
        have : (1 : 𝒪) • v = 0 := congrArg Subtype.val h1
        rw [one_smul] at this
        exact hv this
      have hN_eqv : (𝒪 ⧸ kerf) ≃ₗ[𝒪] N := LinearMap.quotKerEquivOfSurjective f hf_surj
      have hker_ne_bot : kerf ≠ ⊥ := by
        intro hbot
        have hlen_N : Module.length 𝒪 N = Module.length 𝒪 𝒪 := by
          rw [← hN_eqv.length_eq, hbot]
          exact (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq
        have hO_top : Module.length 𝒪 𝒪 = ⊤ := by
          by_contra hfin
          have hfin' : IsFiniteLength 𝒪 𝒪 := Module.length_ne_top_iff.mp hfin
          have hArt : IsArtinianRing 𝒪 := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin').2
          have hField : IsField 𝒪 := IsArtinianRing.isField_of_isDomain 𝒪
          exact IsDiscreteValuationRing.not_isField 𝒪 hField
        have hle := Module.length_le_of_injective N.subtype (Submodule.subtype_injective N)
        rw [hlen_N, hO_top, hlen] at hle
        exact ENat.natCast_ne_top L (top_le_iff.mp hle)
      obtain ⟨d0, hd0⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hker_ne_bot hϖ
      have hd0_pos : 0 < d0 := by
        by_contra h0
        have hd00 : d0 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hd00, pow_zero, Ideal.span_singleton_one] at hd0
        exact hker_ne_top hd0
      have hlen_N : Module.length 𝒪 N = (d0 : ℕ∞) := by
        rw [← hN_eqv.length_eq, hd0, length_quotient_span_pow hϖ d0]
      have hexact := Module.length_eq_add_of_exact N.subtype N.mkQ
        (Submodule.subtype_injective N) (Submodule.mkQ_surjective N)
        (fun y => by simp [Submodule.Quotient.mk_eq_zero])
      rw [hlen, hlen_N] at hexact
      have hd0_le : d0 ≤ L := by
        have hle : (d0 : ℕ∞) ≤ (L : ℕ∞) := by rw [hexact]; exact le_self_add
        exact Nat.cast_le.mp hle
      have hlen_Q : Module.length 𝒪 (M ⧸ N) = ((L - d0 : ℕ) : ℕ∞) := by
        have hsum : ((d0 : ℕ) : ℕ∞) + ((L - d0 : ℕ) : ℕ∞) = (L : ℕ∞) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hd0_le]
        rw [← hsum] at hexact
        exact (WithTop.add_left_cancel (ENat.natCast_ne_top d0) hexact).symm
      obtain ⟨r', y', d', c', hspan', hrel', hsum'⟩ := ih (L - d0) (by omega) (M ⧸ N) hlen_Q
      have hlift : ∀ j : Fin r', ∃ u : M, N.mkQ u = y' j :=
        fun j => Submodule.mkQ_surjective N (y' j)
      choose u hu using hlift
      have hlift_rel : ∀ j : Fin r', ∃ a0 : 𝒪,
          (ϖ ^ d' j) • u j - ∑ k : Fin r', (if k < j then c' j k • u k else 0) = a0 • v := by
        intro j
        have hq : N.mkQ ((ϖ ^ d' j) • u j - ∑ k : Fin r', if k < j then c' j k • u k else 0) = 0 := by
          rw [map_sub, map_smul, hu j, map_sum, hrel' j]
          have hsum_eq : (∑ k : Fin r', N.mkQ (if k < j then c' j k • u k else 0)) =
              ∑ k : Fin r', if k < j then c' j k • y' k else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp [hu]
          rw [hsum_eq, sub_self]
        have hmem : (ϖ ^ d' j) • u j - ∑ k : Fin r', (if k < j then c' j k • u k else 0) ∈ N :=
          (Submodule.Quotient.mk_eq_zero N).mp hq
        obtain ⟨a0, ha0⟩ := Submodule.mem_span_singleton.mp hmem
        exact ⟨a0, ha0.symm⟩
      choose a0 ha0 using hlift_rel
      let x : Fin (r' + 1) → M := Fin.cons v u
      let d : Fin (r' + 1) → ℕ := Fin.cons d0 d'
      let c : Fin (r' + 1) → Fin (r' + 1) → 𝒪 :=
        Fin.cons (fun _ => 0) (fun j => Fin.cons (a0 j) (c' j))
      refine ⟨r' + 1, x, d, c, ?_, ?_, ?_⟩
      · rw [eq_top_iff]
        intro m _
        have hqm : N.mkQ m ∈ Submodule.span 𝒪 (Set.range y') := hspan'.symm ▸ Submodule.mem_top
        have hrange : N.mkQ '' Set.range u = Set.range y' := by
          rw [← Set.range_comp]
          exact congrArg Set.range (funext hu)
        rw [← hrange, ← Submodule.map_span] at hqm
        obtain ⟨w, hw, hwq⟩ := hqm
        have hdiff : m - w ∈ N := (Submodule.Quotient.mk_eq_zero N).mp (by
          rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact hwq.symm)
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hdiff
        have hv_mem : v ∈ Submodule.span 𝒪 (Set.range x) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hw_mem : w ∈ Submodule.span 𝒪 (Set.range x) := by
          refine Submodule.span_mono ?_ hw
          rintro _ ⟨j, rfl⟩
          exact ⟨j.succ, rfl⟩
        have hm : m = a • v + w := by rw [ha]; abel
        rw [hm]
        exact Submodule.add_mem _ (Submodule.smul_mem _ a hv_mem) hw_mem
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [x, d, Fin.cons_zero]
          have h0 : ∀ j : Fin (r' + 1), ¬ (j < 0) := fun j => Fin.not_lt_zero j
          simp only [h0, ↓reduceIte, Finset.sum_const_zero]
          have hmem : ϖ ^ d0 ∈ kerf := hd0.symm ▸ Ideal.subset_span rfl
          exact congrArg Subtype.val hmem
        · intro j
          simp only [x, d, c, Fin.cons_succ]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]
          have := ha0 j
          rw [sub_eq_iff_eq_add] at this
          rw [this, add_comm]
      · simp only [d, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum']
        omega

end DVRModules

section TorsionExponent

variable {𝒪 T : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [CommRing T] [Algebra 𝒪 T] [Module.Finite 𝒪 T] [Module.Free 𝒪 T]

private lemma exists_torsion_exponent {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (πT : T →ₐ[𝒪] 𝒪) (c : ℕ)
    (hη : (RingHom.ker πT.toRingHom).annihilator.map πT.toRingHom = Ideal.span {ϖ ^ c}) :
    ∃ e : ℕ, ∀ m : ℕ, e + c ≤ m → ∀ v : T,
      (∀ x ∈ RingHom.ker πT.toRingHom, ∃ y : T, v * x = (ϖ ^ m) • y) →
      πT v ∈ Ideal.span {ϖ ^ c} := by
  let IT : Ideal T := RingHom.ker πT.toRingHom
  let ITM : Submodule 𝒪 T := IT.restrictScalars 𝒪
  let μ : T →ₗ[𝒪] (ITM →ₗ[𝒪] T) :=
    { toFun := fun t =>
        { toFun := fun x => t * x.1
          map_add' := fun x y => mul_add t x.1 y.1
          map_smul' := fun a x => by
            change t * (a • x.1) = a • (t * x.1)
            rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
      map_add' := fun t₁ t₂ => by ext x; exact add_mul t₁ t₂ x.1
      map_smul' := fun a t => by
        ext x
        change (a • t) * x.1 = a • (t * x.1)
        rw [smul_mul_assoc] }
  have hNoeth𝒪 : IsNoetherianRing 𝒪 := inferInstance
  have hNoethT : IsNoetherian 𝒪 T := isNoetherian_of_isNoetherianRing_of_finite 𝒪 T
  have hFinIT : Module.Finite 𝒪 ITM := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ITM)
  have hFinHom : Module.Finite 𝒪 (ITM →ₗ[𝒪] T) := Module.Finite.linearMap 𝒪 𝒪 ITM T
  let Q := (ITM →ₗ[𝒪] T) ⧸ LinearMap.range μ
  have hNoethQ : IsNoetherian 𝒪 Q := isNoetherian_of_isNoetherianRing_of_finite 𝒪 Q
  let tors : Submodule 𝒪 Q :=
    { carrier := {q : Q | ∃ k : ℕ, (ϖ ^ k) • q = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro q₁ q₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨k₁ + k₂, ?_⟩
        rw [smul_add, pow_add, mul_comm (ϖ ^ k₁), mul_smul, hk₁, smul_zero, zero_add,
          mul_comm (ϖ ^ k₂), mul_smul, hk₂, smul_zero]
      smul_mem' := by
        rintro a q ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [smul_comm, hk, smul_zero] }
  have hfg : tors.FG := IsNoetherian.noetherian tors
  obtain ⟨S, hS⟩ := hfg
  have hexp : ∀ q ∈ S, ∃ k : ℕ, (ϖ ^ k) • q = 0 := fun q hq =>
    (hS ▸ Submodule.subset_span hq : q ∈ tors)
  let kfun : Q → ℕ := fun q => if h : q ∈ tors then h.choose else 0
  let e : ℕ := S.sup kfun
  have hkill : ∀ q ∈ tors, (ϖ ^ e) • q = 0 := by
    intro q hq
    rw [← hS] at hq
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [smul_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [smul_comm, hx, smul_zero]) hq
    intro s hs
    have hstors : s ∈ tors := hS ▸ Submodule.subset_span hs
    have hle : kfun s ≤ e := Finset.le_sup hs
    have hk : (ϖ ^ kfun s) • s = 0 := by
      simp only [kfun, dif_pos hstors]
      exact hstors.choose_spec
    have hpow : ϖ ^ e = ϖ ^ (e - kfun s) * ϖ ^ kfun s := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hk, smul_zero]
  refine ⟨e, fun m hm v hv => ?_⟩
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hϖm_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ_ne
  have htf : Module.IsTorsionFree 𝒪 T := inferInstance
  have huniq : ∀ x : ITM, ∃! y : T, v * x.1 = (ϖ ^ m) • y := by
    intro x
    obtain ⟨y, hy⟩ := hv x.1 x.2
    refine ⟨y, hy, fun y' hy' => ?_⟩
    have hsub : (ϖ ^ m) • (y' - y) = 0 := by
      rw [smul_sub, ← hy', ← hy, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hϖm_ne)
  let g : ITM →ₗ[𝒪] T :=
    { toFun := fun x => (huniq x).choose
      map_add' := fun x y => by
        symm
        apply (huniq (x + y)).choose_spec.2
        rw [smul_add, ← (huniq x).choose_spec.1, ← (huniq y).choose_spec.1]
        exact mul_add v x.1 y.1
      map_smul' := fun a x => by
        symm
        apply (huniq (a • x)).choose_spec.2
        rw [smul_comm, ← (huniq x).choose_spec.1]
        change v * (a • x.1) = a • (v * x.1)
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
  have hμv : μ v = (ϖ ^ m) • g := by
    ext x
    exact (huniq x).choose_spec.1
  have hgtors : (LinearMap.range μ).mkQ g ∈ tors := by
    refine ⟨m, ?_⟩
    rw [← map_smul, ← hμv]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
  have hkill_g : (LinearMap.range μ).mkQ ((ϖ ^ e) • g) = 0 := by
    rw [map_smul]
    exact hkill _ hgtors
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hkill_g
  have hann : v - (ϖ ^ (m - e)) • u ∈ IT.annihilator := by
    rw [Submodule.mem_annihilator]
    intro x hx
    change (v - (ϖ ^ (m - e)) • u) * x = 0
    have h1 : μ (v - (ϖ ^ (m - e)) • u) = 0 := by
      rw [map_sub, map_smul, hμv, hu, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), sub_self]
    exact congrArg (fun (f : ITM →ₗ[𝒪] T) => f ⟨x, hx⟩) h1
  have hmem1 : πT (v - (ϖ ^ (m - e)) • u) ∈ Ideal.span {ϖ ^ c} := by
    rw [← hη]
    exact Ideal.mem_map_of_mem πT.toRingHom hann
  have hmem2 : πT ((ϖ ^ (m - e)) • u) ∈ Ideal.span {ϖ ^ c} := by
    rw [map_smul, smul_eq_mul]
    have hpow : ϖ ^ (m - e) = ϖ ^ c * ϖ ^ (m - e - c) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hv_eq : πT v = πT (v - (ϖ ^ (m - e)) • u) + πT ((ϖ ^ (m - e)) • u) := by
    rw [← map_add, sub_add_cancel]
  rw [hv_eq]
  exact Ideal.add_mem _ hmem1 hmem2

end TorsionExponent

section ArtinianLocalStep

private lemma nilpotent_isUnit_one_sub {S : Type*} [CommRing S] {x : S} {s : ℕ}
    (hx : x ^ s = 0) : IsUnit (1 - x) := by
  have hgeom : (1 - x) * ∑ k ∈ Finset.range s, x ^ k = 1 := by
    have := geom_sum_mul x s
    linear_combination -this - hx
  exact isUnit_of_dvd_one ⟨∑ k ∈ Finset.range s, x ^ k, hgeom.symm⟩

private lemma local_of_nilpotent_maximal {S : Type*} [CommRing S] [Nontrivial S]
    (M : Ideal S) (hM : M.IsMaximal) (s : ℕ) (hMs : M ^ s = ⊥) : IsLocalRing S := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : x ∈ M
  · right
    have hpow : x ^ s ∈ M ^ s := Ideal.pow_mem_pow hx s
    rw [hMs, Ideal.mem_bot] at hpow
    exact nilpotent_isUnit_one_sub hpow
  · left
    have htop : M ⊔ Ideal.span {x} = ⊤ :=
      hM.out.2 (M ⊔ Ideal.span {x}) (lt_of_le_of_ne le_sup_left fun h =>
        hx (h.symm ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have h1 : (1 : S) ∈ M ⊔ Ideal.span {x} := htop ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨m, hm, _, hy, hmy⟩ := h1
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨z, rfl⟩ := hy
    have hxz : x * z = 1 - m := by linear_combination hmy
    have hmpow : m ^ s ∈ M ^ s := Ideal.pow_mem_pow hm s
    rw [hMs, Ideal.mem_bot] at hmpow
    have hu : IsUnit (x * z) := hxz ▸ nilpotent_isUnit_one_sub hmpow
    exact isUnit_of_mul_isUnit_left hu

private lemma idempotent_zero_of_mem_maximal {S : Type*} [CommRing S] [IsLocalRing S]
    {u : S} (hu : u * u = u) (hmem : u ∈ maximalIdeal S) : u = 0 := by
  have hu1 : IsUnit (1 - u) := by
    by_contra hnu
    have h1u : 1 - u ∈ maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h1 : (1 : S) ∈ maximalIdeal S := by
      have := Ideal.add_mem _ hmem h1u
      simpa only [add_sub_cancel] using this
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hmul : (1 - u) * u = 0 := by rw [sub_mul, one_mul, hu, sub_self]
  exact hu1.mul_right_eq_zero.mp hmul

private lemma double_dual_knockout
    {𝒪 T B0 : Type} {ιT : Type*} [Fintype ιT]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing T] [Algebra 𝒪 T] [Module.Free 𝒪 T]
    (πT : T →ₐ[𝒪] 𝒪) {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (c e m L : ℕ) (hm : e + 2 * c + 1 ≤ m) (hLc : L ≤ c)
    (htors : ∀ m' : ℕ, e + c ≤ m' → ∀ v : T,
      (∀ x ∈ RingHom.ker πT.toRingHom, ∃ y : T, v * x = (ϖ ^ m') • y) →
      πT v ∈ Ideal.span {ϖ ^ c})
    (hA_max : (Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) ϖ} :
      Ideal (𝒪 ⧸ Ideal.span {ϖ ^ m})).IsMaximal)
    [CommRing B0] [IsLocalRing B0] [Algebra (𝒪 ⧸ Ideal.span {ϖ ^ m}) B0]
    (Tm : Type) [CommRing Tm] [Algebra (𝒪 ⧸ Ideal.span {ϖ ^ m}) Tm]
    (qT : T →+* Tm) (hqT_surj : Function.Surjective qT)
    (hqT_ker : ∀ t : T, qT t = 0 ↔ t ∈ Ideal.span {(algebraMap 𝒪 T ϖ) ^ m})
    (hqT_alg : ∀ x : 𝒪, ∀ t : T,
      qT (algebraMap 𝒪 T x * t) =
        algebraMap (𝒪 ⧸ Ideal.span {ϖ ^ m}) Tm (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) x) * qT t)
    (bTm : Module.Basis ιT (𝒪 ⧸ Ideal.span {ϖ ^ m}) Tm)
    (πTm : Tm →ₐ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m}))
    (hπTm_qT : ∀ t : T, πTm (qT t) = Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (πT t))
    (α : B0 →ₐ[𝒪 ⧸ Ideal.span {ϖ ^ m}] Tm) (hα_surj : Function.Surjective α)
    (lam0 : B0 →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m}))
    (hlam0_bij : Function.Bijective (fun b : B0 =>
      (lam0.comp (LinearMap.mulLeft (𝒪 ⧸ Ideal.span {ϖ ^ m}) b) :
        B0 →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m}))))
    (detB0 : B0)
    (hdetB0_ann : detB0 ∈ (RingHom.ker (πTm.comp α).toRingHom).annihilator)
    (hdetB0_val : (πTm.comp α) detB0 =
      (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) ϖ) ^ L) :
    RingHom.ker α.toRingHom = ⊥ := by
  let I𝒪m : Ideal 𝒪 := Ideal.span {ϖ ^ m}
  let A := 𝒪 ⧸ I𝒪m
  let qA : 𝒪 →+* A := Ideal.Quotient.mk I𝒪m
  let ϖA : A := qA ϖ
  let πB0 : B0 →ₐ[A] A := πTm.comp α
  let K : Ideal B0 := RingHom.ker α.toRingHom
  let IT : Ideal T := RingHom.ker πT.toRingHom
  let ITm : Ideal Tm := RingHom.ker πTm.toRingHom
  obtain ⟨t0, ht0⟩ := hlam0_bij.2 πB0.toLinearMap
  have ht0_spec : ∀ x : B0, lam0 (t0 * x) = πB0 x := fun x =>
    congrArg (fun (g : B0 →ₗ[A] A) => g x) ht0
  have hdetB0_eq : detB0 = algebraMap A B0 (lam0 detB0) * t0 := by
    apply hlam0_bij.1
    ext x
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    have hdiff_ker : x - algebraMap A B0 (πB0 x) ∈ RingHom.ker πB0.toRingHom := by
      change πB0 (x - algebraMap A B0 (πB0 x)) = 0
      rw [map_sub, πB0.commutes]
      exact sub_self _
    have hmul0 : detB0 * (x - algebraMap A B0 (πB0 x)) = 0 :=
      (Submodule.mem_annihilator.mp hdetB0_ann) _ hdiff_ker
    have hmul_eq : detB0 * x = (πB0 x) • detB0 := by
      have : detB0 * x = detB0 * algebraMap A B0 (πB0 x) :=
        sub_eq_zero.mp (by rw [← mul_sub]; exact hmul0)
      rw [this, mul_comm, ← Algebra.smul_def]
    rw [hmul_eq, map_smul, mul_assoc, ← Algebra.smul_def, map_smul, ht0_spec, smul_eq_mul,
      smul_eq_mul, mul_comm]
  have hϖL_dvd_t0 : ϖA ^ L = lam0 detB0 * πB0 t0 := by
    have h1 := congrArg πB0 hdetB0_eq
    rw [map_mul, πB0.commutes] at h1
    rw [← hdetB0_val]
    exact h1
  have hK_le : K ≤ RingHom.ker πB0.toRingHom := by
    intro x hx
    change πTm (α x) = 0
    rw [show α x = 0 from hx, map_zero]
  have ht0_annK : t0 ∈ K.annihilator := by
    rw [Submodule.mem_annihilator]
    intro x hx
    apply hlam0_bij.1
    ext z
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, zero_mul, map_zero]
    change lam0 ((t0 * x) * z) = 0
    rw [mul_assoc, ht0_spec, map_mul, show πB0 x = 0 from hK_le hx, zero_mul]
  let J_A : Ideal A := K.annihilator.map πB0.toRingHom
  let J_O : Ideal 𝒪 := Ideal.comap qA J_A
  have hJ_O_ne_bot : J_O ≠ ⊥ := by
    intro hbot
    have hmem : ϖ ^ m ∈ J_O := by
      rw [Ideal.mem_comap]
      have hq0 : qA (ϖ ^ m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      change qA (ϖ ^ m) ∈ J_A
      rw [hq0]
      exact J_A.zero_mem
    rw [hbot, Ideal.mem_bot] at hmem
    exact pow_ne_zero m hϖ.ne_zero hmem
  obtain ⟨k, hk_eq⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ_O_ne_bot hϖ
  have hJA_eq : J_A = Ideal.span {ϖA ^ k} := by
    apply le_antisymm
    · intro a ha
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hx : x ∈ J_O := ha
      rw [hk_eq, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le]
      rintro _ rfl
      have hmem : ϖ ^ k ∈ J_O := hk_eq.symm ▸ Ideal.subset_span rfl
      simpa [J_O, ϖA, map_pow] using hmem
  have hϖL_in_JA : ϖA ^ L ∈ J_A := by
    rw [hϖL_dvd_t0]
    exact Ideal.mul_mem_left J_A _ (Ideal.mem_map_of_mem πB0.toRingHom ht0_annK)
  have hk_le_L : k ≤ L := by
    have hmem : ϖ ^ L ∈ J_O := by
      rw [Ideal.mem_comap]
      simpa [ϖA, map_pow] using hϖL_in_JA
    rw [hk_eq, Ideal.mem_span_singleton] at hmem
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy⟩ := hmem
    have hpow : ϖ ^ k = ϖ ^ L * ϖ ^ (k - L) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [hpow, mul_assoc] at hy
    have h1 : 1 = ϖ ^ (k - L) * y := mul_left_cancel₀ (pow_ne_zero L hϖ.ne_zero) (by
      rw [mul_one]; exact hy)
    have hu : IsUnit (ϖ ^ (k - L)) := isUnit_of_dvd_one ⟨y, h1⟩
    exact hϖ.not_isUnit ((isUnit_pow_iff (by omega : k - L ≠ 0)).mp hu)
  have hdual_corr : ∀ f : Tm →ₗ[A] A, ∃! s : B0,
      s ∈ K.annihilator ∧ ∀ x : B0, lam0 (s * x) = f (α x) := by
    intro f
    obtain ⟨s, hs⟩ := hlam0_bij.2 (f.comp α.toLinearMap)
    have hspec : ∀ x : B0, lam0 (s * x) = f (α x) := fun x =>
      congrArg (fun (g : B0 →ₗ[A] A) => g x) hs
    have hs_ann : s ∈ K.annihilator := by
      rw [Submodule.mem_annihilator]
      intro y hy
      apply hlam0_bij.1
      ext z
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, zero_mul, map_zero]
      change lam0 ((s * y) * z) = 0
      rw [mul_assoc, hspec (y * z), map_mul, show α y = 0 from hy, zero_mul, map_zero]
    refine ⟨s, ⟨hs_ann, hspec⟩, fun s' ⟨_, hspec'⟩ => ?_⟩
    apply hlam0_bij.1
    ext z
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hspec' z, hspec z]
  let dualF : ιT → (Tm →ₗ[A] A) := fun i => bTm.coord i
  let sDual : ιT → B0 := fun i => (hdual_corr (dualF i)).choose
  have hsDual_ann : ∀ i : ιT, sDual i ∈ K.annihilator :=
    fun i => (hdual_corr (dualF i)).choose_spec.1.1
  have hsDual_spec : ∀ i : ιT, ∀ x : B0, lam0 (sDual i * x) = bTm.coord i (α x) :=
    fun i => (hdual_corr (dualF i)).choose_spec.1.2
  have hπs_mem : ∀ i : ιT, ∃ ci : A, πB0 (sDual i) = ϖA ^ k * ci := by
    intro i
    have hmem : πB0 (sDual i) ∈ J_A := Ideal.mem_map_of_mem πB0.toRingHom (hsDual_ann i)
    rw [hJA_eq, Ideal.mem_span_singleton] at hmem
    exact hmem
  choose cDual hcDual using hπs_mem
  let vbar : Tm := ∑ i : ιT, cDual i • bTm i
  let ubar : Tm := ϖA ^ k • vbar
  obtain ⟨uB0, huB0⟩ := hα_surj ubar
  have hkey_lam : ∀ s ∈ K.annihilator, lam0 (s * uB0) = πB0 s := by
    intro s hs
    have hkerK : ∀ x ∈ K, lam0 (s * x) = 0 := by
      intro x hx
      rw [show s * x = 0 from (Submodule.mem_annihilator.mp hs) x hx, map_zero]
    let xi : ιT → B0 := fun i => (hα_surj (bTm i)).choose
    have hxi : ∀ i, α (xi i) = bTm i := fun i => (hα_surj (bTm i)).choose_spec
    have hfs_eq : ∀ x : B0, lam0 (s * x) = ∑ i : ιT, (bTm.coord i (α x)) * lam0 (s * xi i) := by
      intro x
      have hy_exp : α x = ∑ i : ιT, bTm.coord i (α x) • bTm i := (bTm.sum_repr (α x)).symm
      have hdiff_K : x - ∑ i : ιT, bTm.coord i (α x) • xi i ∈ K := by
        change α (x - ∑ i : ιT, bTm.coord i (α x) • xi i) = 0
        rw [map_sub, map_sum]
        have hsum : (∑ i : ιT, α (bTm.coord i (α x) • xi i)) =
            ∑ i : ιT, bTm.coord i (α x) • bTm i := by
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hxi i]
        rw [hsum, ← hy_exp, sub_self]
      have h0 : lam0 (s * (x - ∑ i : ιT, bTm.coord i (α x) • xi i)) = 0 := hkerK _ hdiff_K
      rw [mul_sub, map_sub, sub_eq_zero, Finset.mul_sum, map_sum] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul]
    have hs_decomp : s = ∑ i : ιT, lam0 (s * xi i) • sDual i := by
      apply hlam0_bij.1
      ext x
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.sum_mul, map_sum]
      rw [hfs_eq x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, hsDual_spec i x, smul_eq_mul, mul_comm]
    have hlhs : lam0 (s * uB0) = ∑ i : ιT, lam0 (s * xi i) * (ϖA ^ k * cDual i) := by
      rw [hfs_eq uB0, huB0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoord : bTm.coord i ubar = ϖA ^ k * cDual i := by
        simp only [ubar, vbar, map_smul, map_sum, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [bTm.coord_apply, bTm.repr_self, Finsupp.single_eq_same, mul_one]
        · intro j _ hji
          rw [bTm.coord_apply, bTm.repr_self, Finsupp.single_apply, if_neg hji, mul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hcoord, mul_comm]
    have hrhs : πB0 s = ∑ i : ιT, lam0 (s * xi i) * (ϖA ^ k * cDual i) := by
      conv_lhs => rw [hs_decomp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hcDual i]
    rw [hlhs, hrhs]
  have hubar_ann : ∀ y ∈ ITm, ubar * y = 0 := by
    intro y hy
    obtain ⟨x, rfl⟩ := hα_surj y
    have hx_ker : x ∈ RingHom.ker πB0.toRingHom := hy
    have hcoord0 : ∀ i : ιT, bTm.coord i (α (x * uB0)) = 0 := by
      intro i
      rw [← hsDual_spec i (x * uB0), ← mul_assoc]
      have hsx_ann : sDual i * x ∈ K.annihilator :=
        Ideal.mul_mem_right x _ (hsDual_ann i)
      rw [hkey_lam (sDual i * x) hsx_ann, map_mul, show πB0 x = 0 from hx_ker, mul_zero]
    have hα0 : α (x * uB0) = 0 := by
      rw [← bTm.sum_repr (α (x * uB0))]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← bTm.coord_apply, hcoord0 i, zero_smul]
    rw [map_mul, huB0, mul_comm] at hα0
    exact hα0
  obtain ⟨vT, hvT⟩ := hqT_surj vbar
  have hvT_div : ∀ x ∈ IT, ∃ y : T, vT * x = (ϖ ^ (m - k)) • y := by
    intro x hx
    have hq0 : qT ((ϖ ^ k) • (vT * x)) = 0 := by
      have h1 : qT ((ϖ ^ k) • (vT * x)) = ubar * qT x := by
        rw [Algebra.smul_def, hqT_alg, map_mul, hvT]
        change algebraMap A Tm (qA (ϖ ^ k)) * (vbar * qT x) = (qA ϖ ^ k • vbar) * qT x
        rw [map_pow, Algebra.smul_def, mul_assoc]
      rw [h1]
      apply hubar_ann (qT x)
      change πTm (qT x) = 0
      rw [hπTm_qT, show πT x = 0 from hx, map_zero]
    rw [hqT_ker, Ideal.mem_span_singleton] at hq0
    obtain ⟨y, hy⟩ := hq0
    have hpow : (ϖ ^ m) • y = (ϖ ^ k) • ((ϖ ^ (m - k)) • y) := by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (by omega)]
    have hy' : (ϖ ^ k) • (vT * x) = (ϖ ^ k) • ((ϖ ^ (m - k)) • y) := by
      rw [← hpow]
      simpa [Algebra.smul_def, map_pow] using hy
    have hsub : (ϖ ^ k) • (vT * x - (ϖ ^ (m - k)) • y) = 0 := by
      rw [smul_sub, hy', sub_self]
    have htf : Module.IsTorsionFree 𝒪 T := inferInstance
    have hzero := (smul_eq_zero.mp hsub).resolve_left (pow_ne_zero k hϖ.ne_zero)
    exact ⟨y, sub_eq_zero.mp hzero⟩
  have hπT_vT : πT vT ∈ Ideal.span {ϖ ^ c} := htors (m - k) (by omega) vT hvT_div
  have hπt0_mem : πB0 t0 ∈ Ideal.span {ϖA ^ (k + c)} := by
    have h1 : πB0 t0 = πB0 uB0 := by
      rw [← hkey_lam t0 ht0_annK, ht0_spec]
    have h2 : πB0 uB0 = ϖA ^ k * qA (πT vT) := by
      change πTm (α uB0) = _
      rw [huB0, map_smul, ← hvT, hπTm_qT]
      rfl
    rw [h1, h2]
    rw [Ideal.mem_span_singleton] at hπT_vT
    obtain ⟨z, hz⟩ := hπT_vT
    rw [hz, map_mul, map_pow, ← mul_assoc, ← pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hϖL_mem_kc : ϖA ^ L ∈ Ideal.span {ϖA ^ (k + c)} := by
    rw [hϖL_dvd_t0]
    exact Ideal.mul_mem_left _ _ hπt0_mem
  have hk0 : k = 0 := by
    rw [Ideal.mem_span_singleton] at hϖL_mem_kc
    obtain ⟨zA, hzA⟩ := hϖL_mem_kc
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zA
    have hdiff : ϖ ^ L - ϖ ^ (k + c) * z ∈ I𝒪m := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_mul, map_pow, map_pow]
      exact sub_eq_zero.mpr hzA)
    rw [Ideal.mem_span_singleton] at hdiff
    obtain ⟨w, hw⟩ := hdiff
    by_contra hk_ne
    have hL_lt : L < k + c := by omega
    have hL_lt_m : L < m := by omega
    have hpow1 : ϖ ^ (k + c) = ϖ ^ L * ϖ ^ (k + c - L) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hL_lt)]
    have hpow2 : ϖ ^ m = ϖ ^ L * ϖ ^ (m - L) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hL_lt_m)]
    have hfac : ϖ ^ L * 1 = ϖ ^ L * (ϖ ^ (k + c - L) * z + ϖ ^ (m - L) * w) := by
      linear_combination hw + hpow1 * z + hpow2 * w
    have h1 : 1 = ϖ ^ (k + c - L) * z + ϖ ^ (m - L) * w :=
      mul_left_cancel₀ (pow_ne_zero L hϖ.ne_zero) hfac
    have hϖ_dvd : ϖ ∣ (1 : 𝒪) := by
      have hd1 : ϖ ∣ ϖ ^ (k + c - L) := dvd_pow_self ϖ (by omega)
      have hd2 : ϖ ∣ ϖ ^ (m - L) := dvd_pow_self ϖ (by omega)
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hd1 z) (dvd_mul_of_dvd_left hd2 w)
    exact hϖ.not_isUnit (isUnit_of_dvd_one hϖ_dvd)
  have h1_in_JA : (1 : A) ∈ J_A := by
    rw [hJA_eq, hk0, pow_zero]
    exact Ideal.subset_span rfl
  have hex_unit : ∃ s ∈ K.annihilator, πB0 s = 1 := by
    have hmem_im : ∀ y ∈ J_A, ∃ s ∈ K.annihilator, πB0 s = y := by
      intro y hy
      change y ∈ Ideal.span (πB0.toRingHom '' (K.annihilator : Set B0)) at hy
      refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, map_zero _⟩
        (fun u₁ u₂ _ _ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩ =>
          ⟨s₁ + s₂, Submodule.add_mem _ hs₁ hs₂, by rw [map_add, h₁, h₂]⟩)
        (fun a u _ ⟨s, hs, h⟩ =>
          ⟨algebraMap A B0 a * s, Ideal.mul_mem_left _ _ hs,
            by rw [map_mul, πB0.commutes, h]; rfl⟩)
        hy
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
    exact hmem_im 1 h1_in_JA
  obtain ⟨sU, hsU_ann, hsU_one⟩ := hex_unit
  have hsU_unit : IsUnit sU := by
    by_contra hnu
    have hmem_max : sU ∈ maximalIdeal B0 := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have : (Ideal.span {ϖA} : Ideal A).IsMaximal := hA_max
    have hM0_B0_max : (Ideal.comap πB0.toRingHom (Ideal.span {ϖA})).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective πB0.toRingHom
        (fun a => ⟨algebraMap A B0 a, πB0.commutes a⟩)
    have heq_max : maximalIdeal B0 = Ideal.comap πB0.toRingHom (Ideal.span {ϖA}) :=
      IsLocalRing.eq_maximalIdeal hM0_B0_max |>.symm
    rw [heq_max, Ideal.mem_comap] at hmem_max
    change πB0 sU ∈ Ideal.span {ϖA} at hmem_max
    rw [hsU_one] at hmem_max
    exact hA_max.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem_max isUnit_one)
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  exact hsU_unit.mul_right_eq_zero.mp (Submodule.mem_annihilator.mp hsU_ann x hx)

private lemma local_gorenstein_factor_inj
    {𝒪 T Rm Bm : Type} {ιT : Type*} [Fintype ιT]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing T] [Algebra 𝒪 T] [Module.Free 𝒪 T]
    (πT : T →ₐ[𝒪] 𝒪) {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (c e m L : ℕ) (hm : e + 2 * c + 1 ≤ m) (hLc : L ≤ c)
    (htors : ∀ m' : ℕ, e + c ≤ m' → ∀ v : T,
      (∀ x ∈ RingHom.ker πT.toRingHom, ∃ y : T, v * x = (ϖ ^ m') • y) →
      πT v ∈ Ideal.span {ϖ ^ c})
    (hA_max : (Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) ϖ} :
      Ideal (𝒪 ⧸ Ideal.span {ϖ ^ m})).IsMaximal)
    (Tm : Type) [CommRing Tm] [Algebra (𝒪 ⧸ Ideal.span {ϖ ^ m}) Tm]
    (qT : T →+* Tm) (hqT_surj : Function.Surjective qT)
    (hqT_ker : ∀ t : T, qT t = 0 ↔ t ∈ Ideal.span {(algebraMap 𝒪 T ϖ) ^ m})
    (hqT_alg : ∀ x : 𝒪, ∀ t : T,
      qT (algebraMap 𝒪 T x * t) =
        algebraMap (𝒪 ⧸ Ideal.span {ϖ ^ m}) Tm (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) x) * qT t)
    (bTm : Module.Basis ιT (𝒪 ⧸ Ideal.span {ϖ ^ m}) Tm)
    (πTm : Tm →ₐ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m}))
    (hπTm_qT : ∀ t : T, πTm (qT t) = Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (πT t))
    [CommRing Rm] [IsLocalRing Rm] [Algebra (𝒪 ⧸ Ideal.span {ϖ ^ m}) Rm]
    (φm : Rm →ₐ[𝒪 ⧸ Ideal.span {ϖ ^ m}] Tm) (hφm_surj : Function.Surjective φm)
    [CommRing Bm] [Algebra (𝒪 ⧸ Ideal.span {ϖ ^ m}) Bm]
    [IsNoetherianRing Bm] [IsArtinian (𝒪 ⧸ Ideal.span {ϖ ^ m}) Bm]
    (ψ : Bm →ₐ[𝒪 ⧸ Ideal.span {ϖ ^ m}] Rm) (hψ_surj : Function.Surjective ψ)
    (lam : Bm →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m}))
    (hlam_bij : Function.Bijective (fun b : Bm =>
      (lam.comp (LinearMap.mulLeft (𝒪 ⧸ Ideal.span {ϖ ^ m}) b) :
        Bm →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m}))))
    (detB : Bm)
    (hdetB_ann : ∀ x : Bm, πTm (φm (ψ x)) = 0 → detB * x = 0)
    (hdetB_val : πTm (φm (ψ detB)) =
      (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) ϖ) ^ L) :
    Function.Injective φm := by
  let I𝒪m : Ideal 𝒪 := Ideal.span {ϖ ^ m}
  let A := 𝒪 ⧸ I𝒪m
  let ϖA : A := Ideal.Quotient.mk I𝒪m ϖ
  let πRm : Rm →ₐ[A] A := πTm.comp φm
  let πBm : Bm →ₐ[A] A := πRm.comp ψ
  let M0 : Ideal Bm := Ideal.comap πBm.toRingHom (Ideal.span {ϖA})
  have hstab : ∃ s : ℕ, 1 ≤ s ∧ M0 ^ s = (M0 ^ s) ^ 2 := by
    let chain : ℕ →o (Submodule A Bm)ᵒᵈ :=
      { toFun := fun k => OrderDual.toDual ((M0 ^ (k + 1)).restrictScalars A)
        monotone' := fun k₁ k₂ hle => Ideal.pow_le_pow_right (Nat.add_le_add_right hle 1) }
    obtain ⟨k0, hk0⟩ := IsArtinian.monotone_stabilizes chain
    refine ⟨k0 + 1, Nat.succ_pos k0, ?_⟩
    have h1 := hk0 (2 * (k0 + 1) - 1) (by omega)
    have h2 : (M0 ^ (k0 + 1)).restrictScalars A = (M0 ^ (2 * (k0 + 1))).restrictScalars A := by
      have h' : OrderDual.ofDual (chain k0) = OrderDual.ofDual (chain (2 * (k0 + 1) - 1)) :=
        congrArg OrderDual.ofDual h1
      change (M0 ^ (k0 + 1)).restrictScalars A = (M0 ^ (2 * (k0 + 1) - 1 + 1)).restrictScalars A at h'
      rwa [show 2 * (k0 + 1) - 1 + 1 = 2 * (k0 + 1) by omega] at h'
    have h3 : M0 ^ (k0 + 1) = M0 ^ (2 * (k0 + 1)) := by
      ext x; exact SetLike.ext_iff.mp h2 x
    rw [pow_two, ← pow_add, show (k0 + 1) + (k0 + 1) = 2 * (k0 + 1) by omega]
    exact h3
  obtain ⟨s, hs1, hM0s_idem⟩ := hstab
  have hJ_fg : (M0 ^ s : Submodule Bm Bm).FG := IsNoetherian.noetherian (M0 ^ s)
  have hJ_le : (M0 ^ s : Submodule Bm Bm) ≤ (M0 ^ s) • (M0 ^ s : Submodule Bm Bm) := by
    rw [smul_eq_mul, ← pow_two]
    exact le_of_eq hM0s_idem
  obtain ⟨eIdem, heIdem_mem, heIdem_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (M0 ^ s) (M0 ^ s) hJ_fg hJ_le
  have h1sub_mem : 1 - eIdem ∈ M0 ^ s := by
    have := Submodule.neg_mem (M0 ^ s) heIdem_mem
    simpa using this
  have heIdem_mul_zero : ∀ y ∈ M0 ^ s, eIdem * y = 0 := fun y hy => heIdem_ann y hy
  have heIdem_sq : eIdem * eIdem = eIdem := by
    have h := heIdem_mul_zero (1 - eIdem) h1sub_mem
    linear_combination -h
  have hψ_1sub : ψ (1 - eIdem) = 0 := by
    apply idempotent_zero_of_mem_maximal
    · rw [← map_mul]; congr 1; linear_combination heIdem_sq
    · rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      have huA : IsUnit (πRm (ψ (1 - eIdem))) := hu.map πRm.toRingHom
      have hmemM0 : 1 - eIdem ∈ M0 := Ideal.pow_le_self (by omega : s ≠ 0) h1sub_mem
      have hmemA : πRm (ψ (1 - eIdem)) ∈ Ideal.span {ϖA} := hmemM0
      exact hA_max.ne_top (Ideal.eq_top_of_isUnit_mem _ hmemA huA)
  let Iidem : Ideal Bm := Ideal.span {1 - eIdem}
  let B0 := Bm ⧸ Iidem
  let q0 : Bm →+* B0 := Ideal.Quotient.mk Iidem
  let ψ0_hom : B0 →+* Rm := Ideal.Quotient.lift Iidem ψ.toRingHom (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul]
    change ψ (1 - eIdem) * ψ y = 0
    rw [hψ_1sub, zero_mul])
  have hψ0_surj : Function.Surjective ψ0_hom := by
    intro y
    obtain ⟨b, rfl⟩ := hψ_surj y
    exact ⟨q0 b, rfl⟩
  let ψ0 : B0 →ₐ[A] Rm := ⟨ψ0_hom, fun a => by
    change ψ (algebraMap A Bm a) = algebraMap A Rm a
    exact ψ.commutes a⟩
  let α : B0 →ₐ[A] Tm := φm.comp ψ0
  have hα_surj : Function.Surjective α := hφm_surj.comp hψ0_surj
  let πB0 : B0 →ₐ[A] A := πTm.comp α
  have hB0_nt : Nontrivial B0 := by
    have hA_nt : Nontrivial A := ⟨⟨0, 1, fun h01 =>
      hA_max.ne_top (Ideal.eq_top_of_isUnit_mem _ (h01 ▸ Ideal.zero_mem _) isUnit_one)⟩⟩
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have := congrArg πB0 h01
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  have : Nontrivial B0 := hB0_nt
  have hLocB0 : IsLocalRing B0 := by
    let M0_B0 : Ideal B0 := Ideal.comap πB0.toRingHom (Ideal.span {ϖA})
    have hπB0_surj : Function.Surjective πB0.toRingHom :=
      fun a => ⟨algebraMap A B0 a, πB0.commutes a⟩
    have : (Ideal.span {ϖA} : Ideal A).IsMaximal := hA_max
    have hmax0 : M0_B0.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective πB0.toRingHom hπB0_surj
    have hpow0 : M0_B0 ^ s = ⊥ := by
      have hmap_eq : M0_B0 = Ideal.map q0 M0 := by
        apply le_antisymm
        · intro x hx
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact Ideal.mem_map_of_mem q0 hx
        · rw [Ideal.map_le_iff_le_comap]
          intro b hb
          exact hb
      rw [hmap_eq, ← Ideal.map_pow, eq_bot_iff]
      intro x hx
      rw [Ideal.mem_bot]
      refine Submodule.span_induction ?_ rfl
        (fun u v _ _ hu hv => by rw [hu, hv, add_zero])
        (fun a u _ hu => by rw [hu, smul_zero]) hx
      rintro _ ⟨y, hy, rfl⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.mem_span_singleton]
      refine ⟨y, ?_⟩
      have h0 := heIdem_mul_zero y hy
      linear_combination h0
    exact local_of_nilpotent_maximal M0_B0 hmax0 s hpow0
  have : IsLocalRing B0 := hLocB0
  let lam0_raw : Bm →ₗ[A] A := lam.comp (LinearMap.mulLeft A eIdem)
  have hlam0_ker : ∀ b ∈ Iidem, lam0_raw b = 0 := by
    intro b hb
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨y, rfl⟩ := hb
    change lam (eIdem * ((1 - eIdem) * y)) = 0
    have h0 : eIdem * ((1 - eIdem) * y) = 0 := by
      rw [← mul_assoc, mul_sub, mul_one, heIdem_sq, sub_self, zero_mul]
    rw [h0, map_zero]
  let lam0 : B0 →ₗ[A] A := Submodule.liftQ (Iidem.restrictScalars A) lam0_raw hlam0_ker
  have hlam0_bij : Function.Bijective (fun b : B0 =>
      (lam0.comp (LinearMap.mulLeft A b) : B0 →ₗ[A] A)) := by
    constructor
    · intro x₁ x₂ hEq
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      have hEq_Bm : lam.comp (LinearMap.mulLeft A (eIdem * b₁)) =
          lam.comp (LinearMap.mulLeft A (eIdem * b₂)) := by
        ext z
        have h := congrArg (fun (f : B0 →ₗ[A] A) => f (q0 z)) hEq
        change lam (eIdem * (b₁ * z)) = lam (eIdem * (b₂ * z)) at h
        change lam ((eIdem * b₁) * z) = lam ((eIdem * b₂) * z)
        rw [mul_assoc, mul_assoc]
        exact h
      have heb : eIdem * b₁ = eIdem * b₂ := hlam_bij.1 hEq_Bm
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      refine ⟨b₁ - b₂, ?_⟩
      linear_combination heb
    · intro f
      let ftilde : Bm →ₗ[A] A := f.comp ((Iidem.restrictScalars A).mkQ)
      obtain ⟨c0, hc0⟩ := hlam_bij.2 ftilde
      have hc0_idem : eIdem * c0 = c0 := by
        apply hlam_bij.1
        ext z
        have h1 : lam (c0 * ((1 - eIdem) * z)) = 0 := by
          have := congrArg (fun (g : Bm →ₗ[A] A) => g ((1 - eIdem) * z)) hc0
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ftilde] at this
          rw [this]
          have hq : q0 ((1 - eIdem) * z) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right z _ (Ideal.subset_span rfl))
          change f (q0 ((1 - eIdem) * z)) = 0
          rw [hq, map_zero]
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
        have hrew : eIdem * c0 * z = c0 * z - c0 * ((1 - eIdem) * z) := by ring
        rw [hrew, map_sub, h1, sub_zero]
      refine ⟨q0 c0, ?_⟩
      apply LinearMap.ext
      intro x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      change lam0 (q0 c0 * q0 z) = f (q0 z)
      rw [← map_mul q0]
      change lam (eIdem * (c0 * z)) = f (q0 z)
      rw [← mul_assoc, hc0_idem]
      exact congrArg (fun (g : Bm →ₗ[A] A) => g z) hc0
  have hdetB0_ann : q0 detB ∈ (RingHom.ker πB0.toRingHom).annihilator := by
    rw [Submodule.mem_annihilator]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q0 detB * q0 b = 0
    rw [← map_mul]
    have hb0 : detB * b = 0 := hdetB_ann b hx
    rw [hb0, map_zero]
  have hdetB0_val : (πTm.comp α) (q0 detB) =
      (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) ϖ) ^ L := by
    change πTm (φm (ψ0 (q0 detB))) = _
    have hψ0_eq : ψ0 (q0 detB) = ψ detB := rfl
    rw [hψ0_eq]
    exact hdetB_val
  have hK_bot : RingHom.ker α.toRingHom = ⊥ :=
    double_dual_knockout (B0 := B0) πT hϖ c e m L hm hLc htors hA_max Tm qT hqT_surj hqT_ker hqT_alg
      bTm πTm hπTm_qT α hα_surj lam0 hlam0_bij (q0 detB) hdetB0_ann hdetB0_val
  intro x₁ x₂ hEq
  obtain ⟨b₁, rfl⟩ := hψ0_surj x₁
  obtain ⟨b₂, rfl⟩ := hψ0_surj x₂
  have hdiff : b₁ - b₂ ∈ RingHom.ker α.toRingHom := by
    change φm (ψ0 (b₁ - b₂)) = 0
    rw [map_sub, map_sub]
    change φm (ψ0_hom b₁) - φm (ψ0_hom b₂) = 0
    rw [hEq, sub_self]
  rw [hK_bot, Ideal.mem_bot] at hdiff
  rw [sub_eq_zero.mp hdiff]

private lemma quot_free_basis
    {𝒪 T : Type} {ιT : Type*} [Fintype ιT]
    [CommRing 𝒪] [CommRing T] [Algebra 𝒪 T]
    (ϖ : 𝒪) (m : ℕ) (bT : Module.Basis ιT 𝒪 T)
    [Algebra (𝒪 ⧸ Ideal.span {ϖ ^ m}) (T ⧸ Ideal.span {(algebraMap 𝒪 T ϖ) ^ m})]
    (halg : ∀ (x : 𝒪) (t : T),
      algebraMap (𝒪 ⧸ Ideal.span {ϖ ^ m}) (T ⧸ Ideal.span {(algebraMap 𝒪 T ϖ) ^ m})
        (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) x) *
        Ideal.Quotient.mk (Ideal.span {(algebraMap 𝒪 T ϖ) ^ m}) t =
        Ideal.Quotient.mk (Ideal.span {(algebraMap 𝒪 T ϖ) ^ m}) (algebraMap 𝒪 T x * t)) :
    ∃ b : Module.Basis ιT (𝒪 ⧸ Ideal.span {ϖ ^ m}) (T ⧸ Ideal.span {(algebraMap 𝒪 T ϖ) ^ m}),
      ∀ i, b i = Ideal.Quotient.mk (Ideal.span {(algebraMap 𝒪 T ϖ) ^ m}) (bT i) := by
  let I𝒪m : Ideal 𝒪 := Ideal.span {ϖ ^ m}
  let A := 𝒪 ⧸ I𝒪m
  let JT : Ideal T := Ideal.span {(algebraMap 𝒪 T ϖ) ^ m}
  let Tm := T ⧸ JT
  let qT : T →+* Tm := Ideal.Quotient.mk JT
  let qA : 𝒪 →+* A := Ideal.Quotient.mk I𝒪m
  let toF : (ιT →₀ A) →ₗ[A] Tm := Finsupp.linearCombination A (fun i => qT (bT i))
  let invF_raw : T →+ (ιT →₀ A) :=
    { toFun := fun t => (bT.repr t).mapRange qA (map_zero qA)
      map_zero' := by ext i; simp
      map_add' := fun t₁ t₂ => by ext i; simp [map_add] }
  have hker_inv : ∀ t ∈ JT, invF_raw t = 0 := by
    intro t ht
    rw [Ideal.mem_span_singleton] at ht
    obtain ⟨u, rfl⟩ := ht
    ext i
    change qA (bT.repr ((algebraMap 𝒪 T ϖ) ^ m * u) i) = 0
    have hsmul : (algebraMap 𝒪 T ϖ) ^ m * u = (ϖ ^ m) • u := by
      rw [← map_pow, Algebra.smul_def]
    rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let invF_add : Tm →+ (ιT →₀ A) := QuotientAddGroup.lift JT.toAddSubgroup invF_raw hker_inv
  let invF : Tm →ₗ[A] (ιT →₀ A) :=
    { toAddHom := invF_add.toAddHom
      map_smul' := fun a y => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hsm : (Ideal.Quotient.mk I𝒪m x) • (Ideal.Quotient.mk JT t) =
            Ideal.Quotient.mk JT (algebraMap 𝒪 T x * t) := by
          rw [Algebra.smul_def]; exact halg x t
        rw [hsm]
        ext i
        change qA (bT.repr (algebraMap 𝒪 T x * t) i) = qA x * qA (bT.repr t i)
        rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] }
  have hlinv : ∀ y : Tm, toF (invF y) = y := by
    intro y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ht := (bT.sum_repr t).symm
    conv_rhs => rw [ht]
    change Finsupp.linearCombination A (fun i => qT (bT i)) ((bT.repr t).mapRange qA (map_zero qA)) =
      qT (∑ i : ιT, bT.repr t i • bT i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro _; exact zero_smul _ _),
      Finsupp.sum_fintype _ _ (by intro _; exact zero_smul _ _), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    exact halg (bT.repr t i) (bT i)
  have hrinv : ∀ f : ιT →₀ A, invF (toF f) = f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single i a =>
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [toF, Finsupp.linearCombination_single]
      have hsm : (Ideal.Quotient.mk I𝒪m x) • qT (bT i) = qT (algebraMap 𝒪 T x * bT i) := by
        rw [Algebra.smul_def]; exact halg x (bT i)
      rw [hsm]
      ext j
      change qA (bT.repr (algebraMap 𝒪 T x * bT i) j) = Finsupp.single i (qA x) j
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, bT.repr_self]
      by_cases hji : j = i
      · subst hji; simp
      · simp [Ne.symm hji]
  exact ⟨Module.Basis.ofRepr (LinearEquiv.ofLinearMap invF toF (LinearMap.ext hrinv) (LinearMap.ext hlinv)),
    fun i => by change toF (Finsupp.single i 1) = qT (bT i); simp [toF]⟩

private lemma mvPoly_surj_and_lift_sq
    {A Rm : Type} [CommRing A] [CommRing Rm] [Algebra A Rm]
    (πRm : Rm →ₐ[A] A) (n r : ℕ) (xRm : Fin r → Rm)
    (hIRm_pow : (RingHom.ker πRm.toRingHom) ^ n = ⊥)
    (hIRm_eq_span_x : RingHom.ker πRm.toRingHom = Ideal.span (Set.range xRm)) :
    let ev : MvPolynomial (Fin r) A →ₐ[A] Rm := MvPolynomial.aeval xRm
    Function.Surjective ev ∧
    (∀ z ∈ (RingHom.ker πRm.toRingHom) ^ 2, ∃ g : MvPolynomial (Fin r) A,
      ev g = z ∧ ∀ s ∈ g.support, 2 ≤ monDeg s) := by
  intro ev
  let IRm : Ideal Rm := RingHom.ker πRm.toRingHom
  have hxRm_mem : ∀ i : Fin r, xRm i ∈ IRm := fun i => by
    change xRm i ∈ RingHom.ker πRm.toRingHom
    rw [hIRm_eq_span_x]; exact Ideal.subset_span ⟨i, rfl⟩
  have hev_step : ∀ k : ℕ, ∀ w ∈ IRm ^ k,
      ∃ p : MvPolynomial (Fin r) A, ev p - w ∈ IRm ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro w _
      refine ⟨MvPolynomial.C (πRm w), ?_⟩
      rw [pow_one]
      change πRm (ev (MvPolynomial.C (πRm w)) - w) = 0
      rw [map_sub, MvPolynomial.aeval_C, AlgHom.commutes]
      exact sub_self _
    | succ k ihk =>
      intro w hw
      rw [pow_succ] at hw
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro u hu v hv
        obtain ⟨p, hp⟩ := ihk u hu
        have hv' : v ∈ Ideal.span (Set.range xRm) := by
          rw [← hIRm_eq_span_x]; exact hv
        rw [Ideal.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨coeff, rfl⟩ := hv'
        let lin : MvPolynomial (Fin r) A :=
          ∑ i : Fin r, MvPolynomial.C (πRm (coeff i)) * MvPolynomial.X i
        refine ⟨p * lin, ?_⟩
        have hlin_mem : ev lin ∈ IRm := by
          simp only [lin, map_sum, map_mul, ev, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxRm_mem i)
        have hlin_diff : ev lin - ∑ i : Fin r, coeff i * xRm i ∈ IRm ^ 2 := by
          have hrew : ev lin - ∑ i : Fin r, coeff i * xRm i =
              ∑ i : Fin r, (algebraMap A Rm (πRm (coeff i)) - coeff i) * xRm i := by
            simp only [lin, map_sum, map_mul, ev, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hrew]
          refine Ideal.sum_mem _ fun i _ => ?_
          rw [pow_two]
          refine Ideal.mul_mem_mul ?_ (hxRm_mem i)
          change πRm (algebraMap A Rm (πRm (coeff i)) - coeff i) = 0
          rw [map_sub, AlgHom.commutes]
          exact sub_self _
        have hsplit : ev (p * lin) - u * ∑ i : Fin r, coeff i * xRm i =
            (ev p - u) * ev lin + u * (ev lin - ∑ i : Fin r, coeff i * xRm i) := by
          rw [map_mul]; ring
        rw [hsplit]
        refine Ideal.add_mem _ ?_ ?_
        · rw [pow_succ]
          exact Ideal.mul_mem_mul hp hlin_mem
        · rw [show k + 1 + 1 = k + 2 by omega, pow_add]
          exact Ideal.mul_mem_mul hu hlin_diff
      · rintro u₁ u₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        refine ⟨p₁ + p₂, ?_⟩
        rw [map_add, show ev p₁ + ev p₂ - (u₁ + u₂) = (ev p₁ - u₁) + (ev p₂ - u₂) by ring]
        exact Ideal.add_mem _ hp₁ hp₂
  have hev_down : ∀ t : ℕ, ∀ z ∈ IRm ^ (n - t), ∃ p : MvPolynomial (Fin r) A, ev p = z := by
    intro t
    induction t with
    | zero =>
      intro z hz
      rw [Nat.sub_zero, hIRm_pow, Ideal.mem_bot] at hz
      exact ⟨0, by rw [map_zero, hz]⟩
    | succ t ih =>
      intro z hz
      by_cases htn : n ≤ t
      · have h0 : n - (t + 1) = 0 := by omega
        have h0' : n - t = 0 := by omega
        exact ih z (h0' ▸ (h0 ▸ hz))
      · obtain ⟨p₁, hp₁⟩ := hev_step (n - (t + 1)) z hz
        rw [show n - (t + 1) + 1 = n - t by omega] at hp₁
        obtain ⟨p₂, hp₂⟩ := ih (ev p₁ - z) hp₁
        refine ⟨p₁ - p₂, ?_⟩
        rw [map_sub, hp₂, sub_sub_cancel]
  have hev_surj : Function.Surjective ev := by
    intro y
    have hy : y ∈ IRm ^ (n - n) := by
      rw [Nat.sub_self, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    exact hev_down n y hy
  refine ⟨hev_surj, ?_⟩
  intro z hz
  rw [pow_two, hIRm_eq_span_x] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    rw [Ideal.mem_span_range_iff_exists_fun] at hu hv
    obtain ⟨cu, rfl⟩ := hu
    obtain ⟨cv, rfl⟩ := hv
    choose pu hpu using fun i => hev_surj (cu i)
    choose pv hpv using fun j => hev_surj (cv j)
    let g : MvPolynomial (Fin r) A :=
      (∑ i : Fin r, pu i * MvPolynomial.X i) * (∑ j : Fin r, pv j * MvPolynomial.X j)
    refine ⟨g, ?_, ?_⟩
    · simp only [g, map_mul, map_sum, ev, MvPolynomial.aeval_X, hpu, hpv]
    · intro s hs
      have hs' : s ∈ ((∑ i : Fin r, pu i * MvPolynomial.X i) *
          (∑ j : Fin r, pv j * MvPolynomial.X j)).support := hs
      rw [Finset.sum_mul] at hs'
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs')
      rw [Finset.mul_sum] at hi
      obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hi)
      have hrew : pu i * MvPolynomial.X i * (pv j * MvPolynomial.X j) =
          (pu i * pv j) * MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
        have hXX : (MvPolynomial.X i : MvPolynomial (Fin r) A) * MvPolynomial.X j =
            MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        rw [← hXX]; ring
      rw [hrew] at hij
      have hsupp := MvPolynomial.support_mul _ _ hij
      obtain ⟨t₁, _, t₂, ht₂, rfl⟩ := Finset.mem_add.mp hsupp
      have ht₂_eq : t₂ = Finsupp.single i 1 + Finsupp.single j 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht₂)
      rw [ht₂_eq, monDeg_add, monDeg_add, monDeg_single, monDeg_single]
      omega
  · rintro z₁ z₂ ⟨g₁, hg₁, hd₁⟩ ⟨g₂, hg₂, hd₂⟩
    refine ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂], fun s hs => ?_⟩
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact hd₁ s h
    · exact hd₂ s h

private lemma artinian_step
    {𝒪 R T : Type} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra 𝒪 R]
    [CommRing T] [IsLocalRing T] [Algebra 𝒪 T] [Module.Finite 𝒪 T] [Module.Free 𝒪 T]
    (φ : R →ₐ[𝒪] T) (hφ : Function.Surjective φ)
    (πR : R →ₐ[𝒪] 𝒪) (πT : T →ₐ[𝒪] 𝒪) (hπ : πT.comp φ = πR)
    {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (c e : ℕ)
    (htors : ∀ m : ℕ, e + c ≤ m → ∀ v : T,
      (∀ x ∈ RingHom.ker πT.toRingHom, ∃ y : T, v * x = (ϖ ^ m) • y) →
      πT v ∈ Ideal.span {ϖ ^ c})
    (hlen_cot : Module.length 𝒪 (RingHom.ker πR.toRingHom).Cotangent ≤ (c : ℕ∞))
    (m n : ℕ) (hm : e + 2 * c + 1 ≤ m) (hn : 2 ≤ n)
    (hITn : (RingHom.ker πT.toRingHom) ^ n ≤ Ideal.span {(algebraMap 𝒪 T ϖ) ^ m}) :
    RingHom.ker φ.toRingHom ≤
      Ideal.span {(algebraMap 𝒪 R ϖ) ^ m} ⊔ (RingHom.ker πR.toRingHom) ^ n := by
  let IR : Ideal R := RingHom.ker πR.toRingHom
  let IT : Ideal T := RingHom.ker πT.toRingHom
  let I𝒪m : Ideal 𝒪 := Ideal.span {ϖ ^ m}
  let A := 𝒪 ⧸ I𝒪m
  let qA : 𝒪 →+* A := Ideal.Quotient.mk I𝒪m
  let ϖA : A := qA ϖ
  have hm_pos : 0 < m := by omega
  have hI𝒪m_ne_top : I𝒪m ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝒪) ∈ I𝒪m := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    have hpow_u : IsUnit (ϖ ^ m) := isUnit_of_dvd_one h1
    exact hϖ.not_isUnit ((isUnit_pow_iff hm_pos.ne').mp hpow_u)
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI𝒪m_ne_top
  let JR : Ideal R := Ideal.span {(algebraMap 𝒪 R ϖ) ^ m} ⊔ IR ^ n
  let JT : Ideal T := Ideal.span {(algebraMap 𝒪 T ϖ) ^ m}
  let Rm := R ⧸ JR
  let Tm := T ⧸ JT
  let qR : R →+* Rm := Ideal.Quotient.mk JR
  let qT : T →+* Tm := Ideal.Quotient.mk JT
  have hπR_JR : ∀ x ∈ JR, qA (πR x) = 0 := by
    intro x hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [map_add, map_add]
    have hu0 : qA (πR u) = 0 := by
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨r, rfl⟩ := hu
      rw [map_mul, map_pow, πR.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    have hv0 : πR v = 0 := Ideal.pow_le_self (by omega) hv
    rw [hu0, hv0, map_zero, add_zero]
  have hπT_JT : ∀ x ∈ JT, qA (πT x) = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨t, rfl⟩ := hx
    rw [map_mul, map_pow, πT.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let πRm_hom : Rm →+* A := Ideal.Quotient.lift JR (qA.comp πR.toRingHom) hπR_JR
  let πTm_hom : Tm →+* A := Ideal.Quotient.lift JT (qA.comp πT.toRingHom) hπT_JT
  have hφ_JR : ∀ x ∈ JR, qT (φ x) = 0 := by
    intro x hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [map_add, map_add]
    have hu0 : qT (φ u) = 0 := by
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨r, rfl⟩ := hu
      rw [map_mul, map_pow, φ.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    have hv0 : qT (φ v) = 0 := by
      have hφ_mem : φ v ∈ IT ^ n := by
        have hmap : Ideal.map φ.toRingHom (IR ^ n) ≤ IT ^ n := by
          rw [Ideal.map_pow]
          apply pow_le_pow_left'
          rw [Ideal.map_le_iff_le_comap]
          intro y hy
          change πT (φ y) = 0
          have : πT (φ y) = πR y := congrArg (fun (f : R →ₐ[𝒪] 𝒪) => f y) hπ
          rw [this]
          exact hy
        exact hmap (Ideal.mem_map_of_mem φ.toRingHom hv)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hITn hφ_mem)
    rw [hu0, hv0, add_zero]
  let φm_hom : Rm →+* Tm := Ideal.Quotient.lift JR (qT.comp φ.toRingHom) hφ_JR
  have hφm_surj : Function.Surjective φm_hom := by
    intro y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hφ t
    exact ⟨qR r, rfl⟩
  have hA_R : ∀ a ∈ I𝒪m, qR (algebraMap 𝒪 R a) = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
  have hA_T : ∀ a ∈ I𝒪m, qT (algebraMap 𝒪 T a) = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let algAR : A →+* Rm := Ideal.Quotient.lift I𝒪m (qR.comp (algebraMap 𝒪 R)) hA_R
  let algAT : A →+* Tm := Ideal.Quotient.lift I𝒪m (qT.comp (algebraMap 𝒪 T)) hA_T
  let : Algebra A Rm := algAR.toAlgebra
  let : Algebra A Tm := algAT.toAlgebra
  have hπRm_alg : ∀ a : A, πRm_hom (algebraMap A Rm a) = a := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    change qA (πR (algebraMap 𝒪 R x)) = qA x
    rw [πR.commutes]; rfl
  have hπTm_alg : ∀ a : A, πTm_hom (algebraMap A Tm a) = a := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    change qA (πT (algebraMap 𝒪 T x)) = qA x
    rw [πT.commutes]; rfl
  have hφm_alg : ∀ a : A, φm_hom (algebraMap A Rm a) = algebraMap A Tm a := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    change qT (φ (algebraMap 𝒪 R x)) = qT (algebraMap 𝒪 T x)
    rw [φ.commutes]
  let πRm : Rm →ₐ[A] A := ⟨πRm_hom, hπRm_alg⟩
  let πTm : Tm →ₐ[A] A := ⟨πTm_hom, hπTm_alg⟩
  let φm : Rm →ₐ[A] Tm := ⟨φm_hom, hφm_alg⟩
  have hπm_comp : πTm.comp φm = πRm := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change qA (πT (φ r)) = qA (πR r)
    rw [show πT (φ r) = πR r from congrArg (fun (f : R →ₐ[𝒪] 𝒪) => f r) hπ]
  let IRm : Ideal Rm := RingHom.ker πRm.toRingHom
  have hIRm_eq : IRm = Ideal.map qR IR := by
    apply le_antisymm
    · intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hq : qA (πR r) = 0 := hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
      obtain ⟨b, hb⟩ := hq
      let r' := r - algebraMap 𝒪 R (ϖ ^ m * b)
      have hr' : r' ∈ IR := by
        change πR (r - algebraMap 𝒪 R (ϖ ^ m * b)) = 0
        rw [map_sub, πR.commutes, hb]
        exact sub_self _
      have hqr : qR r = qR r' := by
        have hr_eq : r = r' + algebraMap 𝒪 R (ϖ ^ m * b) := (sub_add_cancel r _).symm
        have hzero : qR (algebraMap 𝒪 R (ϖ ^ m * b)) = 0 := by
          rw [map_mul, map_pow]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
        rw [hr_eq, map_add, hzero, add_zero]
      rw [hqr]
      exact Ideal.mem_map_of_mem qR hr'
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change qA (πR r) = 0
      rw [show πR r = 0 from hr, map_zero]
  have hIRm_pow : IRm ^ n = ⊥ := by
    rw [hIRm_eq, ← Ideal.map_pow, eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    refine Submodule.span_induction ?_ rfl
      (fun u v _ _ hu hv => by rw [hu, hv, add_zero])
      (fun a u _ hu => by rw [hu, smul_zero]) hx
    rintro _ ⟨r, hr, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hr)
  -- Basis of Tm over A from basis of T over 𝒪
  let bT := Module.Free.chooseBasis 𝒪 T
  let : Fintype (Module.Free.ChooseBasisIndex 𝒪 T) := Module.Free.ChooseBasisIndex.fintype 𝒪 T
  let ιT := Module.Free.ChooseBasisIndex 𝒪 T
  obtain ⟨bTm, _⟩ := quot_free_basis ϖ m bT (fun x t => (map_mul qT (algebraMap 𝒪 T x) t).symm)
  have hlen_lt_top : Module.length 𝒪 IR.Cotangent ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top c) hlen_cot
  set L : ℕ := (Module.length 𝒪 IR.Cotangent).toNat
  have hlen_eq : Module.length 𝒪 IR.Cotangent = (L : ℕ∞) :=
    (ENat.natCast_toNat hlen_lt_top).symm
  have hL_le_c : L ≤ c := Nat.cast_le.mp (hlen_eq ▸ hlen_cot)
  obtain ⟨r, xcot, d, cmat, hspan_cot, hrel_cot, hsum_d⟩ :=
    exists_lowerTriangular_presentation hϖ L IR.Cotangent hlen_eq
  have hlift_x : ∀ i : Fin r, ∃ u : IR, IR.toCotangent u = xcot i :=
    fun i => IR.toCotangent_surjective (xcot i)
  choose xR hxR using hlift_x
  let xRm : Fin r → Rm := fun i => qR (xR i).1
  have hxRm_mem : ∀ i : Fin r, xRm i ∈ IRm := fun i => by
    rw [hIRm_eq]; exact Ideal.mem_map_of_mem qR (xR i).2
  have hIRm_eq_span_x : IRm = Ideal.span (Set.range xRm) := by
    let Jx : Ideal Rm := Ideal.span (Set.range xRm)
    have hJx_le : Jx ≤ IRm := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hxRm_mem i)
    have hstep : IRm ≤ Jx ⊔ IRm ^ 2 := by
      intro y hy
      rw [hIRm_eq] at hy
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun u v _ _ hu hv => Submodule.add_mem _ hu hv)
        (fun a u _ hu => Submodule.smul_mem _ a hu) hy
      rintro _ ⟨u, hu, rfl⟩
      have hmem : IR.toCotangent ⟨u, hu⟩ ∈ Submodule.span 𝒪 (Set.range xcot) :=
        hspan_cot.symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨coeff, hcoeff⟩ := hmem
      have hdiff_cot : IR.toCotangent (⟨u, hu⟩ - ∑ i : Fin r, (algebraMap 𝒪 R (coeff i)) • xR i) = 0 := by
        rw [map_sub, map_sum]
        have hsum_c : (∑ i : Fin r, IR.toCotangent ((algebraMap 𝒪 R (coeff i)) • xR i)) =
            ∑ i : Fin r, coeff i • xcot i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hxR i, IsScalarTower.algebraMap_smul]
        rw [hsum_c, hcoeff, sub_self]
      have hdiff_sq : (u - ∑ i : Fin r, algebraMap 𝒪 R (coeff i) * (xR i).1) ∈ IR ^ 2 := by
        have h := (IR.toCotangent_eq_zero _).mp hdiff_cot
        have hval : ((⟨u, hu⟩ - ∑ i : Fin r, (algebraMap 𝒪 R (coeff i)) • xR i : IR) : R) =
            u - ∑ i : Fin r, algebraMap 𝒪 R (coeff i) * (xR i).1 := by
          simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
        rwa [hval] at h
      have hrew : qR u = (∑ i : Fin r, qR (algebraMap 𝒪 R (coeff i)) * xRm i) +
          qR (u - ∑ i : Fin r, algebraMap 𝒪 R (coeff i) * (xR i).1) := by
        simp only [map_sub, map_sum, map_mul, xRm]
        abel
      rw [hrew]
      refine Submodule.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
      · refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [hIRm_eq, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem qR hdiff_sq
    have hpow_ind : ∀ k : ℕ, 1 ≤ k → IRm ≤ Jx ⊔ IRm ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hprev := ih (by omega)
          calc IRm ≤ Jx ⊔ IRm ^ k := hprev
            _ ≤ Jx ⊔ (Jx ⊔ IRm ^ 2) * IRm ^ (k - 1) := by
              refine sup_le_sup_left ?_ Jx
              have hkpow : IRm ^ k = IRm * IRm ^ (k - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
              rw [hkpow]
              exact Ideal.mul_mono_left hstep
            _ = Jx ⊔ (Jx * IRm ^ (k - 1) ⊔ IRm ^ 2 * IRm ^ (k - 1)) := by rw [Ideal.sup_mul]
            _ ≤ Jx ⊔ IRm ^ (k + 1) := by
              refine sup_le le_sup_left (sup_le ?_ ?_)
              · exact le_trans (Submodule.mul_le.mpr fun a ha _ _ => Ideal.mul_mem_right _ _ ha)
                  le_sup_left
              · rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
                exact le_sup_right
    have hfinal := hpow_ind n (by omega)
    rw [hIRm_pow, sup_bot_eq] at hfinal
    exact le_antisymm hfinal hJx_le
  -- Surjective A-algebra hom ev : MvPolynomial (Fin r) A →ₐ[A] Rm sending X i ↦ xRm i
  let ev : MvPolynomial (Fin r) A →ₐ[A] Rm := MvPolynomial.aeval xRm
  obtain ⟨hev_surj, hlift_sq⟩ := mvPoly_surj_and_lift_sq πRm n r xRm hIRm_pow hIRm_eq_span_x
  -- Lift each lower-triangular relation from IR.Cotangent to Rm and then to g_i of deg ≥ 2
  have hrel_Rm : ∀ i : Fin r,
      algebraMap A Rm (ϖA ^ d i) * xRm i -
        (∑ j : Fin r, if j < i then algebraMap A Rm (qA (cmat i j)) * xRm j else 0) ∈ IRm ^ 2 := by
    intro i
    have hcot0 : IR.toCotangent ((ϖ ^ d i) • xR i -
        ∑ j : Fin r, if j < i then cmat i j • xR j else 0) = 0 := by
      rw [map_sub, map_sum]
      have h1 : IR.toCotangent ((ϖ ^ d i) • xR i) = (ϖ ^ d i) • xcot i := by
        rw [← IsScalarTower.algebraMap_smul R, map_smul, hxR i, IsScalarTower.algebraMap_smul]
      have h2 : (∑ j : Fin r, IR.toCotangent (if j < i then cmat i j • xR j else 0)) =
          ∑ j : Fin r, if j < i then cmat i j • xcot j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [← IsScalarTower.algebraMap_smul R, map_smul, hxR j, IsScalarTower.algebraMap_smul]
        · simp
      rw [h1, h2, hrel_cot i, sub_self]
    have hmem_sq : ((ϖ ^ d i) • (xR i).1 -
        ∑ j : Fin r, if j < i then cmat i j • (xR j).1 else 0) ∈ IR ^ 2 := by
      have h := (IR.toCotangent_eq_zero _).mp hcot0
      have hval : (((ϖ ^ d i) • xR i -
          ∑ j : Fin r, if j < i then cmat i j • xR j else 0 : IR) : R) =
          (ϖ ^ d i) • (xR i).1 - ∑ j : Fin r, if j < i then cmat i j • (xR j).1 else 0 := by
        simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rwa [hval] at h
    have hq_mem : qR ((ϖ ^ d i) • (xR i).1 -
        ∑ j : Fin r, if j < i then cmat i j • (xR j).1 else 0) ∈ IRm ^ 2 := by
      rw [hIRm_eq, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem qR hmem_sq
    have hq_eq : qR ((ϖ ^ d i) • (xR i).1 -
        ∑ j : Fin r, if j < i then cmat i j • (xR j).1 else 0) =
        algebraMap A Rm (ϖA ^ d i) * xRm i -
          ∑ j : Fin r, if j < i then algebraMap A Rm (qA (cmat i j)) * xRm j else 0 := by
      rw [map_sub, map_sum]
      congr 1
      · rw [Algebra.smul_def, map_mul]
        change qR (algebraMap 𝒪 R (ϖ ^ d i)) * xRm i = algebraMap A Rm (qA ϖ ^ d i) * xRm i
        rw [← map_pow qA]; rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Algebra.smul_def, map_mul]; rfl
        · simp
    rwa [hq_eq] at hq_mem
  choose g hg_ev hg_deg using fun i => hlift_sq _ (hrel_Rm i)
  -- Choose N ≥ max(2, n, max deg g_i + 1)
  let N : ℕ := max 2 (max n ((Finset.univ.sup (fun i : Fin r => (g i).totalDegree)) + 1))
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by omega
  have hNn : n ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  let aA : Fin r → A := fun i => ϖA ^ d i
  let cA : Fin r → Fin r → A := fun i j => qA (cmat i j)
  let qpoly : Fin r → MvPolynomial (Fin r) A := fun i =>
    MvPolynomial.C (- aA i) * MvPolynomial.X i +
      (∑ j : Fin r, if j < i then MvPolynomial.C (cA i j) * MvPolynomial.X j else 0) + g i
  have hq_deg : ∀ i : Fin r, (qpoly i).totalDegree < N := by
    intro i
    have hg_lt : (g i).totalDegree < N := by
      have h1 : (g i).totalDegree ≤ Finset.univ.sup (fun j : Fin r => (g j).totalDegree) :=
        Finset.le_sup (f := fun j : Fin r => (g j).totalDegree) (Finset.mem_univ i)
      have h2 : (Finset.univ.sup (fun j : Fin r => (g j).totalDegree)) + 1 ≤ N :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hdeg_term : ∀ (u : A) (j : Fin r), (MvPolynomial.C u * MvPolynomial.X j).totalDegree ≤ 1 := by
      intro u j
      calc (MvPolynomial.C u * MvPolynomial.X j).totalDegree
          ≤ (MvPolynomial.C u).totalDegree + (MvPolynomial.X j).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := add_le_add (by simp) (le_of_eq (MvPolynomial.totalDegree_X j))
        _ = 1 := zero_add 1
    have h1 : (MvPolynomial.C (- aA i) * MvPolynomial.X i).totalDegree ≤ 1 := hdeg_term (- aA i) i
    have h2 : (∑ j : Fin r, if j < i then MvPolynomial.C (cA i j) * MvPolynomial.X j else 0).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
      split_ifs
      · exact hdeg_term (cA i j) j
      · simp
    have h3 : (MvPolynomial.C (- aA i) * MvPolynomial.X i +
        ∑ j : Fin r, if j < i then MvPolynomial.C (cA i j) * MvPolynomial.X j else 0).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)
    calc (qpoly i).totalDegree
        ≤ max (MvPolynomial.C (- aA i) * MvPolynomial.X i +
            ∑ j : Fin r, if j < i then MvPolynomial.C (cA i j) * MvPolynomial.X j else 0).totalDegree
            (g i).totalDegree := MvPolynomial.totalDegree_add _ _
      _ < N := max_lt (by omega) hg_lt
  let fpoly : Fin r → MvPolynomial (Fin r) A := fun i => MvPolynomial.X i ^ N - qpoly i
  let IB : Ideal (MvPolynomial (Fin r) A) := Ideal.span (Set.range fpoly)
  let Bm := MvPolynomial (Fin r) A ⧸ IB
  have hev_IB : ∀ p ∈ IB, ev p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (map_zero _)
      (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
      (fun a u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hp
    rintro _ ⟨i, rfl⟩
    have hXN : ev (MvPolynomial.X i ^ N) = 0 := by
      rw [map_pow, MvPolynomial.aeval_X]
      have hpow : xRm i ^ N ∈ IRm ^ n :=
        Ideal.pow_le_pow_right hNn (Ideal.pow_mem_pow (hxRm_mem i) N)
      rwa [hIRm_pow, Ideal.mem_bot] at hpow
    have hf_rew : fpoly i = MvPolynomial.X i ^ N + MvPolynomial.C (aA i) * MvPolynomial.X i -
        (∑ j : Fin r, if j < i then MvPolynomial.C (cA i j) * MvPolynomial.X j else 0) - g i := by
      simp only [fpoly, qpoly, MvPolynomial.C_neg]; ring
    rw [hf_rew, map_sub, map_sub, map_add, hXN, zero_add, hg_ev i]
    simp only [ev, map_mul, map_sum, MvPolynomial.aeval_C, MvPolynomial.aeval_X, aA, cA]
    have hsum_eq : (∑ j : Fin r, MvPolynomial.aeval xRm
        (if j < i then MvPolynomial.C (qA (cmat i j)) * MvPolynomial.X j else 0)) =
        ∑ j : Fin r, if j < i then algebraMap A Rm (qA (cmat i j)) * xRm j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hsum_eq, sub_self]
  let ψ : Bm →ₐ[A] Rm := Ideal.Quotient.liftₐ IB ev hev_IB
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨p, rfl⟩ := hev_surj y
    exact ⟨Ideal.Quotient.mk IB p, rfl⟩
  let πBm : Bm →ₐ[A] A := πRm.comp ψ
  -- Check πBm agrees with evaluation at 0
  have hπBm_eq : ∀ p : MvPolynomial (Fin r) A,
      πBm (Ideal.Quotient.mk IB p) = MvPolynomial.aeval (0 : Fin r → A) p := by
    intro p
    change πRm (ev p) = MvPolynomial.aeval (0 : Fin r → A) p
    have hcomp : πRm.comp ev = MvPolynomial.aeval (0 : Fin r → A) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, ev, MvPolynomial.aeval_X, Pi.zero_apply]
      exact hxRm_mem i
    exact congrArg (fun (f : MvPolynomial (Fin r) A →ₐ[A] A) => f p) hcomp
  -- Apply Section 1 (basis + Gorenstein) and Section 2 (Cramer) to Bm
  let eqvB : Bm ≃ₗ[A] ((Fin r → Fin N) →₀ A) := quotBasisEquiv N qpoly hq_deg
  obtain ⟨lam_raw, hlam_bij_raw⟩ := quotGorensteinEquiv N hN0 qpoly hq_deg
  let lam : Bm →ₗ[A] A := lam_raw
  have hlam_bij : Function.Bijective (fun b : Bm =>
      (lam.comp (LinearMap.mulLeft A b) : Bm →ₗ[A] A)) := hlam_bij_raw
  obtain ⟨detB_raw, hdetB_ann, hdetB_val⟩ := cramer_annihilator_mem N hN2 aA cA g hg_deg
  let detB : Bm := detB_raw
  -- Note πB in cramer_annihilator_mem is equal to πBm!
  have hdetB_ann' : detB ∈ (RingHom.ker πBm.toRingHom).annihilator := by
    rw [Submodule.mem_annihilator] at hdetB_ann ⊢
    intro x hx
    apply hdetB_ann x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change MvPolynomial.aeval (0 : Fin r → A) p = 0
    rw [← hπBm_eq p]
    exact hx
  have hdetB_val' : πBm detB = ϖA ^ L := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective detB
    have h1 : πBm detB = ∏ i : Fin r, aA i := by
      rw [← hp, hπBm_eq p]
      have h2 : (Ideal.Quotient.mk IB p : Bm) = detB_raw := hp
      rw [← h2] at hdetB_val
      exact hdetB_val
    rw [h1]
    simp only [aA, Finset.prod_pow_eq_pow_sum, hsum_d]
  -- Split off local Artinian factor B0 of Bm
  -- First, A is local with maximal ideal Ideal.span {ϖA} and A ⧸ Ideal.span {ϖA} ≃ 𝒪 ⧸ (ϖ)
  have hA_max_pow : (Ideal.span {ϖA} : Ideal A) ^ m = ⊥ := by
    rw [Ideal.span_singleton_pow, eq_bot_iff, Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, Ideal.mem_bot]
    change qA ϖ ^ m = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hA_max : (Ideal.span {ϖA} : Ideal A).IsMaximal := by
    have hcomap : Ideal.comap qA (Ideal.span {ϖA}) = Ideal.span {ϖ} := by
      apply le_antisymm
      · intro x hx
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hx
        obtain ⟨y, hy⟩ := hx
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hdiff : x - ϖ * z ∈ I𝒪m := Ideal.Quotient.eq_zero_iff_mem.mp (by
          rw [map_sub, map_mul, hy, sub_self])
        rw [Ideal.mem_span_singleton] at hdiff
        obtain ⟨w, hw⟩ := hdiff
        have hpow : ϖ ^ m = ϖ * ϖ ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
        have hx_eq : x = ϖ * (z + ϖ ^ (m - 1) * w) := by
          linear_combination hw + hpow * w
        exact Ideal.mem_span_singleton.mpr ⟨z + ϖ ^ (m - 1) * w, hx_eq⟩
      · rw [Ideal.span_le]
        rintro _ rfl
        exact Ideal.subset_span rfl
    have hmax_O : (Ideal.span {ϖ} : Ideal 𝒪).IsMaximal := by
      rw [← hϖ.maximalIdeal_eq]
      exact IsLocalRing.maximalIdeal.isMaximal 𝒪
    refine ⟨⟨?_, fun J hJ => ?_⟩⟩
    · intro htop
      have h1 : (1 : 𝒪) ∈ Ideal.span {ϖ} := by
        rw [← hcomap, Ideal.mem_comap, map_one, htop]
        exact Submodule.mem_top
      exact hmax_O.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · have hlt : Ideal.span {ϖ} < Ideal.comap qA J := by
        rw [← hcomap]
        refine lt_of_le_of_ne (Ideal.comap_mono hJ.le) fun heq => hJ.ne ?_
        apply le_antisymm hJ.le
        intro a ha
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hx : x ∈ Ideal.comap qA J := ha
        rw [← heq] at hx
        exact hx
      have htop_O : Ideal.comap qA J = ⊤ := hmax_O.out.2 _ hlt
      have h1 : (1 : 𝒪) ∈ Ideal.comap qA J := htop_O ▸ Submodule.mem_top
      have h1A : (1 : A) ∈ J := by simpa [Ideal.mem_comap] using h1
      exact Ideal.eq_top_of_isUnit_mem _ h1A isUnit_one
  have hLocRm : IsLocalRing Rm := by
    have hJR_ne_top : JR ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ JR := htop ▸ Submodule.mem_top
      have h0 := hπR_JR 1 h1
      rw [map_one, map_one] at h0
      exact one_ne_zero h0
    have : Nontrivial Rm := Ideal.Quotient.nontrivial_iff.mpr hJR_ne_top
    exact IsLocalRing.of_surjective' qR Ideal.Quotient.mk_surjective
  have : IsLocalRing Rm := hLocRm
  have hArtAO : IsArtinian 𝒪 A :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp (by
      rw [length_quotient_span_pow hϖ m]; exact ENat.natCast_ne_top m))).2
  have : IsArtinianRing A := isArtinian_of_tower 𝒪 hArtAO
  have hFinA : Module.Finite 𝒪 A := Module.Finite.of_surjective (I𝒪m.mkQ) (Submodule.mkQ_surjective _)
  have : IsNoetherianRing A := isNoetherian_of_tower 𝒪 (inferInstance : IsNoetherian 𝒪 A)
  have hFinBmA : Module.Finite A Bm := Module.Finite.equiv eqvB.symm
  have : IsNoetherianRing Bm := isNoetherian_of_tower A (inferInstance : IsNoetherian A Bm)
  have : IsArtinian A Bm := inferInstance
  have hφm_inj : Function.Injective φm := by
    have hdetB_ann'' : ∀ x : Bm, πTm (φm (ψ x)) = 0 → detB * x = 0 := by
      intro x hx
      have hx' : x ∈ RingHom.ker πBm.toRingHom := by
        change πRm (ψ x) = 0
        rw [← hπm_comp]
        exact hx
      exact (Submodule.mem_annihilator.mp hdetB_ann') x hx'
    have hdetB_val'' : πTm (φm (ψ detB)) =
        (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) ϖ) ^ L := by
      have h1 : πTm (φm (ψ detB)) = πBm detB := by
        change (πTm.comp φm) (ψ detB) = πRm (ψ detB)
        rw [hπm_comp]
      rw [h1]
      exact hdetB_val'
    refine local_gorenstein_factor_inj (Rm := Rm) (Bm := Bm) πT hϖ c e m L hm hL_le_c htors hA_max Tm qT
      Ideal.Quotient.mk_surjective (fun t => Ideal.Quotient.eq_zero_iff_mem)
      (fun x t => by rw [map_mul]; rfl) bTm πTm (fun _ => rfl) φm hφm_surj ψ hψ_surj
      lam hlam_bij detB ?_ ?_
    · exact hdetB_ann''
    · exact hdetB_val''
  intro r hr
  have hφm_zero : φm (qR r) = φm 0 := by
    rw [map_zero]
    change qT (φ r) = 0
    rw [show φ r = 0 from hr, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hφm_inj hφm_zero)

end ArtinianLocalStep

end WilesNumericalCriterion

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro 𝒪 R T _ _ _ _ _ _ _ _ _ _ _ _ φ hφ πR πT hπ hη_ne_bot hlen_cot
  open IsLocalRing WilesNumericalCriterion in
  -- Pick a uniformizer ϖ of the DVR 𝒪
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪)
  obtain ⟨c, hc⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hη_ne_bot hϖ
  have hlen_c : Module.length 𝒪 (RingHom.ker πR.toRingHom).Cotangent ≤ (c : ℕ∞) := by
    rw [hc, length_quotient_span_pow hϖ c] at hlen_cot
    exact hlen_cot
  obtain ⟨e, htors⟩ := exists_torsion_exponent hϖ πT c hc
  -- Find d ≥ 1 such that (ker πT)^d ≤ Ideal.span {algebraMap 𝒪 T ϖ} (since T / ϖ T is Artinian local)
  let IT : Ideal T := RingHom.ker πT.toRingHom
  let IR : Ideal R := RingHom.ker πR.toRingHom
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ IT ^ d ≤ Ideal.span {algebraMap 𝒪 T ϖ} := by
    let k := 𝒪 ⧸ Ideal.span {ϖ}
    have hmax_O : (Ideal.span {ϖ} : Ideal 𝒪).IsMaximal := by
      rw [← hϖ.maximalIdeal_eq]; exact IsLocalRing.maximalIdeal.isMaximal 𝒪
    let : Field k := Ideal.Quotient.field (Ideal.span {ϖ})
    let Tk := T ⧸ Ideal.span {algebraMap 𝒪 T ϖ}
    let qTk : T →+* Tk := Ideal.Quotient.mk (Ideal.span {algebraMap 𝒪 T ϖ})
    have hTk_nt : Nontrivial Tk := by
      refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
      have h1 : (1 : T) ∈ Ideal.span {algebraMap 𝒪 T ϖ} :=
        Ideal.Quotient.eq_zero_iff_mem.mp h01.symm
      rw [Ideal.mem_span_singleton] at h1
      obtain ⟨t, ht⟩ := h1
      have h1O : (1 : 𝒪) = ϖ * πT t := by
        have := congrArg πT ht
        simpa [AlgHom.commutes] using this
      exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨πT t, h1O⟩)
    have : Nontrivial Tk := hTk_nt
    have hLocTk : IsLocalRing Tk := IsLocalRing.of_surjective' qTk Ideal.Quotient.mk_surjective
    -- Tk is finite-dimensional over k, hence Artinian!
    have hA_Tk : ∀ a ∈ Ideal.span {ϖ}, qTk (algebraMap 𝒪 T a) = 0 := by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      rw [map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    let : Algebra k Tk := (Ideal.Quotient.lift (Ideal.span {ϖ}) (qTk.comp (algebraMap 𝒪 T)) hA_Tk).toAlgebra
    have : IsScalarTower 𝒪 k Tk := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hFinTk_O : Module.Finite 𝒪 Tk :=
      Module.Finite.of_surjective ((Ideal.span {algebraMap 𝒪 T ϖ}).restrictScalars 𝒪).mkQ
        (Submodule.mkQ_surjective _)
    have hFinTk_k : Module.Finite k Tk := Module.Finite.of_restrictScalars_finite 𝒪 k Tk
    have hArtTk : IsArtinian k Tk := inferInstance
    let ITk : Ideal Tk := Ideal.map qTk IT
    -- Every power of ITk stabilizes; ITk ≤ maximalIdeal Tk; Nakayama forces ITk^d = ⊥
    let chain : ℕ →o (Submodule k Tk)ᵒᵈ :=
      { toFun := fun j => OrderDual.toDual ((ITk ^ (j + 1)).restrictScalars k)
        monotone' := fun j₁ j₂ hle => Ideal.pow_le_pow_right (Nat.add_le_add_right hle 1) }
    obtain ⟨j0, hj0⟩ := IsArtinian.monotone_stabilizes chain
    have hstab : ITk ^ (j0 + 1) = ITk ^ (j0 + 2) := by
      have h := hj0 (j0 + 1) (Nat.le_succ j0)
      ext x
      exact SetLike.ext_iff.mp (congrArg OrderDual.ofDual h) x
    have hNoethTk : IsNoetherianRing Tk := isNoetherian_of_tower k (inferInstance : IsNoetherian k Tk)
    have hITk_le_max : ITk ≤ maximalIdeal Tk := by
      refine IsLocalRing.le_maximalIdeal ?_
      intro htop
      have h1 : (1 : Tk) ∈ ITk := htop ▸ Submodule.mem_top
      -- πT descends to Tk → k, killing ITk, contradiction!
      let qk : 𝒪 →+* k := Ideal.Quotient.mk (Ideal.span {ϖ})
      let πTk : Tk →+* k := Ideal.Quotient.lift (Ideal.span {algebraMap 𝒪 T ϖ})
        (qk.comp πT.toRingHom) (by
          intro t ht
          rw [Ideal.mem_span_singleton] at ht
          obtain ⟨u, rfl⟩ := ht
          change qk (πT (algebraMap 𝒪 T ϖ * u)) = 0
          rw [map_mul, πT.commutes]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
      have hzero : ∀ y ∈ ITk, πTk y = 0 := by
        intro y hy
        refine Submodule.span_induction ?_ (map_zero _)
          (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun a u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hy
        rintro _ ⟨t, ht, rfl⟩
        change qk (πT t) = 0
        rw [show πT t = 0 from ht, map_zero]
      have h01 := hzero 1 h1
      rw [map_one] at h01
      exact one_ne_zero h01
    have hpow_bot : ITk ^ (j0 + 1) = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot ITk (ITk ^ (j0 + 1))
        (IsNoetherian.noetherian _)
      · rw [smul_eq_mul, ← pow_succ', hstab]
      · exact le_trans hITk_le_max (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    refine ⟨j0 + 1, Nat.succ_pos j0, ?_⟩
    intro t ht
    have hqt : qTk t ∈ ITk ^ (j0 + 1) := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem qTk ht
    rw [hpow_bot, Ideal.mem_bot] at hqt
    exact Ideal.Quotient.eq_zero_iff_mem.mp hqt
  obtain ⟨d, hd1, hITd⟩ := hex_d
  -- Show ker φ ≤ (maximalIdeal R)^m for all m ≥ e + 2c + 1
  have hϖ_mem_maxR : algebraMap 𝒪 R ϖ ∈ maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have huO : IsUnit (πR (algebraMap 𝒪 R ϖ)) := hu.map πR.toRingHom
    rw [πR.commutes] at huO
    exact hϖ.not_isUnit huO
  have hIR_le_maxR : IR ≤ maximalIdeal R := by
    refine IsLocalRing.le_maximalIdeal ?_
    intro htop
    have h1 : (1 : R) ∈ IR := htop ▸ Submodule.mem_top
    change πR 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  -- Show ker φ ≤ (maximalIdeal R)^m for all m
  have hker_le_all : ∀ m : ℕ, RingHom.ker φ.toRingHom ≤ maximalIdeal R ^ m := by
    intro m
    set m' := max m (e + 2 * c + 2)
    have hm'_ge : e + 2 * c + 1 ≤ m' := by omega
    have hn_ge2 : 2 ≤ d * m' := by
      have : 2 ≤ m' := by omega
      exact le_trans this (Nat.le_mul_of_pos_left m' hd1)
    have hIT_dm' : IT ^ (d * m') ≤ Ideal.span {(algebraMap 𝒪 T ϖ) ^ m'} := by
      rw [pow_mul, ← Ideal.span_singleton_pow]
      exact pow_le_pow_left' hITd m'
    have hstep := artinian_step φ hφ πR πT hπ hϖ c e htors hlen_c m' (d * m') hm'_ge hn_ge2 hIT_dm'
    refine le_trans hstep (le_trans ?_ (Ideal.pow_le_pow_right (le_max_left m (e + 2 * c + 2))))
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ rfl
      exact Ideal.pow_mem_pow hϖ_mem_maxR m'
    · refine le_trans (pow_le_pow_left' hIR_le_maxR (d * m')) ?_
      exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left m' hd1)
  -- Krull Intersection Theorem on local Noetherian R gives ker φ = ⊥!
  change Function.Injective φ.toRingHom
  rw [RingHom.injective_iff_ker_eq_bot]
  rw [eq_bot_iff]
  have hinf : (⨅ m : ℕ, maximalIdeal R ^ m) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  rw [← hinf]
  exact le_iInf hker_le_all


