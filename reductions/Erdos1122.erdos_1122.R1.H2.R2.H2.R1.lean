import OMAReductions.R_Erdos1122_erdos_1122_R1_H2_R2

-- Reduction Erdos1122.erdos_1122.R1.H2.R2.H2.R1
-- Credit: @justinehler

/-
# Reduction `Erdos1122.erdos_1122.R1.H2.R2.H2.R1`

Substantive complete-additivity upgrade and odd-step doubling reduction for
`Erdos1122.erdos_1122.R1.H2.R2.H2`:

1. **Affine density-0 toolkit**: proves unconditionally that finite unions and affine preimages
   `{t | a * t + b ∈ S}` (`0 < a`) of natural-density-0 sets have natural density 0, and that
   every natural-density-0 set in `ℕ` has nonempty complement.
2. **Telescoping coprime-shift sandwich**: for any additive `f : ℕ → ℝ` with density-0 descents
   `D = {n | 1 ≤ n ∧ f (n + 1) < f n}`, any `k ≥ 2`, `n ≥ 1`, and `Q = (k * n)!`, every `s ≥ 1`
   avoiding the affine shifts `j * (j + 1) * Q * s + j`, `j * (j + 1) * Q * s - (j + 1)`
   (`n ≤ j < k * n`), and `k * n * Q * s - k + r` (`0 ≤ r < 2 * k`) in `D` satisfies
   `|f (k * n) - (f k + f n)| ≤ f (n * Q * s + 1) - f (n * Q * s - 1)`.
3. **Complete-additivity upgrade & odd-step rewriting**: if in addition
   `{n | 1 ≤ n ∧ ε ≤ f (n + 1) - f n}` has natural density 0 for every `ε > 0`, then `f` is
   completely additive (`∀ᵉ (a > 0) (b > 0), f (a * b) = f a + f b`), so every odd step
   `n = 2 * m - 1` (`m ≥ 2`) rewrites `f (n + 1) = f (2 * m) = f 2 + f m` even when `m` is even.
4. **Structural split**: reduces `Erdos1122.erdos_1122.R1.H2.R2.H2` to:
   - `H1`: density-0 descents force density-0 large upward jumps `ε ≤ f (n + 1) - f n`;
   - `H2`: nonnegativity `0 ≤ f 2` for completely additive `f` with density-0 jumps;
   - `H3`: doubling bound `f (2 * m - 1) ≤ f 2 + f m` (`2 ≤ m`) for completely additive `f`
     with density-0 jumps and `0 ≤ f 2`.
-/

namespace OMA.R_Erdos1122_erdos_1122_R1_H2_R2_H2_R1

open Filter Set
open scoped Topology

-- ============================================================================
-- Section 1: Natural-density-0 closure under unions and affine preimages
-- ============================================================================

private lemma hasDensity_zero_union {S T : Set ℕ}
    (hS : S.HasDensity 0) (hT : T.HasDensity 0) : (S ∪ T).HasDensity 0 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio] at hS hT ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hS.add hT) (fun n => by positivity) (fun n => ?_)
  have hsub : (S ∪ T) ∩ Set.Iio n = (S ∩ Set.Iio n) ∪ (T ∩ Set.Iio n) := Set.union_inter_distrib_right _ _ _
  have hle : ((S ∪ T) ∩ Set.Iio n).ncard ≤ (S ∩ Set.Iio n).ncard + (T ∩ Set.Iio n).ncard := by
    rw [hsub]
    exact Set.ncard_union_le _ _
  have hleR : (((S ∪ T) ∩ Set.Iio n).ncard : ℝ) ≤
      ((S ∩ Set.Iio n).ncard : ℝ) + ((T ∩ Set.Iio n).ncard : ℝ) := by exact_mod_cast hle
  rw [← add_div]
  exact div_le_div_of_nonneg_right hleR (Nat.cast_nonneg n)

private lemma hasDensity_zero_biUnion {ι : Type*} (I : Finset ι) (F : ι → Set ℕ)
    (hF : ∀ i ∈ I, (F i).HasDensity 0) : (⋃ i ∈ I, F i).HasDensity 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [Set.HasDensity.empty]
  | insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, F i) = F a ∪ (⋃ i ∈ s, F i) := by
      ext x
      simp
    rw [hEq]
    exact hasDensity_zero_union
      (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma hasDensity_zero_preimage_affine {S : Set ℕ} (hS : S.HasDensity 0)
    {a : ℕ} (ha : 0 < a) (b : ℕ) : {t : ℕ | a * t + b ∈ S}.HasDensity 0 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio] at hS ⊢
  have hmul : Tendsto (fun n : ℕ => a * n + b) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun M => ⟨M, fun n hn => ?_⟩
    have h1 : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    omega
  have h1 : Tendsto (fun n : ℕ => ((S ∩ Set.Iio (a * n + b)).ncard : ℝ) / (a * n + b : ℕ))
      atTop (𝓝 0) := hS.comp hmul
  have h2 : Tendsto (fun n : ℕ => ((a * n + b : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (a : ℝ)) := by
    have hdiv : Tendsto (fun n : ℕ => (a : ℝ) + (b : ℝ) / (n : ℝ)) atTop (𝓝 ((a : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (b : ℝ))
    rw [add_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp [hn0]
  have hprod : Tendsto
      (fun n : ℕ => (((S ∩ Set.Iio (a * n + b)).ncard : ℝ) / (a * n + b : ℕ)) *
        (((a * n + b : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using h1.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfin : (S ∩ Set.Iio (a * n + b)).Finite := (Set.finite_Iio _).subset Set.inter_subset_right
  have hinj : Function.Injective (fun t : ℕ => a * t + b) := fun x y hxy => by
    have : a * x = a * y := Nat.add_right_cancel hxy
    exact Nat.eq_of_mul_eq_mul_left ha this
  have hsub : (fun t : ℕ => a * t + b) '' ({t : ℕ | a * t + b ∈ S} ∩ Set.Iio n) ⊆
      S ∩ Set.Iio (a * n + b) := by
    rintro _ ⟨t, ⟨htS, htn⟩, rfl⟩
    refine ⟨htS, ?_⟩
    simp only [Set.mem_Iio] at htn ⊢
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left htn ha) b
  have hcard : ({t : ℕ | a * t + b ∈ S} ∩ Set.Iio n).ncard ≤ (S ∩ Set.Iio (a * n + b)).ncard := by
    rw [← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard hsub hfin
  have hcardR : (({t : ℕ | a * t + b ∈ S} ∩ Set.Iio n).ncard : ℝ) ≤
      ((S ∩ Set.Iio (a * n + b)).ncard : ℝ) := by exact_mod_cast hcard
  have hab_pos : (0 : ℝ) < ((a * n + b : ℕ) : ℝ) := by
    have : 0 < a * n + b := by nlinarith
    exact_mod_cast this
  have hcancel :
      (((S ∩ Set.Iio (a * n + b)).ncard : ℝ) / ((a * n + b : ℕ) : ℝ)) *
        (((a * n + b : ℕ) : ℝ) / (n : ℝ)) =
      ((S ∩ Set.Iio (a * n + b)).ncard : ℝ) / (n : ℝ) := by
    field_simp [hab_pos.ne']
  rw [hcancel]
  exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg n)

private lemma exists_not_mem_of_hasDensity_zero {S : Set ℕ} (hS : S.HasDensity 0) :
    ∃ t : ℕ, t ∉ S := by
  by_contra h
  push Not at h
  have huniv : S = Set.univ := Set.eq_univ_of_forall h
  rw [huniv] at hS
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hS Set.HasDensity.univ_nat_hasDensity_one
  norm_num at h01

-- ============================================================================
-- Section 2: Coprimality and telescoping helpers
-- ============================================================================

private lemma coprime_add_one_of_dvd {m M : ℕ} (h : m ∣ M) : m.Coprime (M + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one <| by
    have hd1 : Nat.gcd m (M + 1) ∣ M := dvd_trans (Nat.gcd_dvd_left m (M + 1)) h
    have hd2 : Nat.gcd m (M + 1) ∣ M + 1 := Nat.gcd_dvd_right m (M + 1)
    simpa using Nat.dvd_sub hd2 hd1

private lemma coprime_sub_one_of_dvd {m M : ℕ} (h : m ∣ M) (hM : 1 ≤ M) : m.Coprime (M - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one <| by
    have hd1 : Nat.gcd m (M - 1) ∣ M := dvd_trans (Nat.gcd_dvd_left m (M - 1)) h
    have hd2 : Nat.gcd m (M - 1) ∣ M - 1 := Nat.gcd_dvd_right m (M - 1)
    have hsub := Nat.dvd_sub hd1 hd2
    rwa [show M - (M - 1) = 1 by omega] at hsub

private lemma monotone_on_interval_of_no_descents {f : ℕ → ℝ} {a L : ℕ}
    (hstep : ∀ r < L, f (a + r) ≤ f (a + r + 1)) :
    ∀ u v, u ≤ v → v ≤ L → f (a + u) ≤ f (a + v) := by
  intro u v huv hvL
  induction v with
  | zero =>
    have hu : u = 0 := by omega
    subst hu
    exact le_rfl
  | succ v ih =>
    by_cases h : u ≤ v
    · exact (ih h (by omega)).trans (by simpa [Nat.add_assoc] using hstep v (by omega))
    · have hu : u = v + 1 := by omega
      subst hu
      exact le_rfl

private lemma telescope_le {g h : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → g (j + 1) - g j ≤ h (j + 1) - h j) :
    g b - g a ≤ h b - h a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 := ih h (fun j hj1 hj2 => hstep j hj1 (by omega))
      have h2 := hstep b h (by omega)
      linarith
    · have ha : a = b + 1 := by omega
      subst ha
      simp

-- ============================================================================
-- Section 3: Telescoping coprime-shift sandwich and complete-additivity upgrade
-- ============================================================================

private lemma abs_sub_mul_le_oscillation (f : ℕ → ℝ)
    (hf : ∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b)
    (hd : {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0)
    {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ}
    (hu : {m | 1 ≤ m ∧ ε ≤ f (m + 1) - f m}.HasDensity 0) :
    |f (k * n) - (f k + f n)| < 2 * ε := by
  let D : Set ℕ := {m | 1 ≤ m ∧ f (m + 1) < f m}
  let U : Set ℕ := {m | 1 ≤ m ∧ ε ≤ f (m + 1) - f m}
  let Q : ℕ := (k * n).factorial
  have hkn2 : 2 ≤ k * n := by nlinarith
  have hQ_ge2 : 2 ≤ Q := le_trans hkn2 (Nat.self_le_factorial (k * n))
  have hQ_pos : 0 < Q := by omega
  let S1 : Set ℕ := ⋃ j ∈ Finset.Ico n (k * n),
    {t : ℕ | (j * (j + 1) * Q) * t + (j * (j + 1) * Q + j) ∈ D}
  let S2 : Set ℕ := ⋃ j ∈ Finset.Ico n (k * n),
    {t : ℕ | (j * (j + 1) * Q) * t + (j * (j + 1) * Q - (j + 1)) ∈ D}
  let S3 : Set ℕ := ⋃ r ∈ Finset.range (2 * k),
    {t : ℕ | (k * n * Q) * t + (k * n * Q - k + r) ∈ D}
  let S4 : Set ℕ := {t : ℕ | (n * Q) * t + (n * Q - 1) ∈ U}
  let S5 : Set ℕ := {t : ℕ | (n * Q) * t + (n * Q) ∈ U}
  have hS1 : S1.HasDensity 0 := by
    refine hasDensity_zero_biUnion _ _ fun j hj => ?_
    have hj_pos : 0 < j := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    exact hasDensity_zero_preimage_affine hd (by positivity) _
  have hS2 : S2.HasDensity 0 := by
    refine hasDensity_zero_biUnion _ _ fun j hj => ?_
    have hj_pos : 0 < j := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    exact hasDensity_zero_preimage_affine hd (by positivity) _
  have hS3 : S3.HasDensity 0 := by
    refine hasDensity_zero_biUnion _ _ fun r _ => ?_
    exact hasDensity_zero_preimage_affine hd (by positivity) _
  have hS4 : S4.HasDensity 0 := hasDensity_zero_preimage_affine hu (by positivity) _
  have hS5 : S5.HasDensity 0 := hasDensity_zero_preimage_affine hu (by positivity) _
  have hBad : (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5).HasDensity 0 :=
    hasDensity_zero_union
      (hasDensity_zero_union
        (hasDensity_zero_union (hasDensity_zero_union hS1 hS2) hS3) hS4) hS5
  obtain ⟨t, ht⟩ := exists_not_mem_of_hasDensity_zero hBad
  have ht1 : t ∉ S1 := fun h => ht (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have ht2 : t ∉ S2 := fun h => ht (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have ht3 : t ∉ S3 := fun h => ht (Or.inl (Or.inl (Or.inr h)))
  have ht4 : t ∉ S4 := fun h => ht (Or.inl (Or.inr h))
  have ht5 : t ∉ S5 := fun h => ht (Or.inr h)
  let s : ℕ := t + 1
  have hs_pos : 0 < s := Nat.succ_pos t
  have hupper_step : ∀ j, n ≤ j → j < k * n →
      f ((j + 1) * Q * s + 1) - f (j * Q * s + 1) ≤ f (j + 1) - f j := by
    intro j hj1 hj2
    have hj_pos : 0 < j := by omega
    have hj_dvd : j ∣ Q := Nat.dvd_factorial hj_pos (by omega)
    have hj1_dvd : j + 1 ∣ Q := Nat.dvd_factorial (by omega) (by omega)
    have hnotD : (j * (j + 1) * Q) * t + (j * (j + 1) * Q + j) ∉ D := by
      intro hmem
      exact ht1 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hmem⟩)
    have hP_eq : (j * (j + 1) * Q) * t + (j * (j + 1) * Q + j) = j * ((j + 1) * Q * s + 1) := by
      dsimp [s]; ring
    have hP1_eq : (j * (j + 1) * Q) * t + (j * (j + 1) * Q + j) + 1 =
        (j + 1) * (j * Q * s + 1) := by
      dsimp [s]; ring
    have hP_pos : 1 ≤ (j * (j + 1) * Q) * t + (j * (j + 1) * Q + j) := by
      rw [hP_eq]; exact Nat.mul_pos hj_pos (Nat.succ_pos _)
    have hle : f ((j * (j + 1) * Q) * t + (j * (j + 1) * Q + j)) ≤
        f ((j * (j + 1) * Q) * t + (j * (j + 1) * Q + j) + 1) := by
      by_contra hlt
      exact hnotD ⟨hP_pos, lt_of_not_ge hlt⟩
    rw [hP1_eq, hP_eq] at hle
    have hcop1 : j.Coprime ((j + 1) * Q * s + 1) :=
      coprime_add_one_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj_dvd (j + 1)) s)
    have hcop2 : (j + 1).Coprime (j * Q * s + 1) :=
      coprime_add_one_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj1_dvd j) s)
    rw [hf j hj_pos ((j + 1) * Q * s + 1) (Nat.succ_pos _) hcop1,
      hf (j + 1) (Nat.succ_pos j) (j * Q * s + 1) (Nat.succ_pos _) hcop2] at hle
    linarith
  have hupper : f (k * n * Q * s + 1) - f (n * Q * s + 1) ≤ f (k * n) - f n :=
    telescope_le (g := fun j => f (j * Q * s + 1)) (h := f) (a := n) (b := k * n)
      (by nlinarith) hupper_step
  have hlower_step : ∀ j, n ≤ j → j < k * n →
      f (j + 1) - f j ≤ f ((j + 1) * Q * s - 1) - f (j * Q * s - 1) := by
    intro j hj1 hj2
    have hj_pos : 0 < j := by omega
    have hj_dvd : j ∣ Q := Nat.dvd_factorial hj_pos (by omega)
    have hj1_dvd : j + 1 ∣ Q := Nat.dvd_factorial (by omega) (by omega)
    have hnotD : (j * (j + 1) * Q) * t + (j * (j + 1) * Q - (j + 1)) ∉ D := by
      intro hmem
      exact ht2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hmem⟩)
    have hbig : j + 1 < j * (j + 1) * Q := by
      have h1 : j + 1 ≤ j * (j + 1) := Nat.le_mul_of_pos_left (j + 1) hj_pos
      nlinarith
    have hP'_eq : (j * (j + 1) * Q) * t + (j * (j + 1) * Q - (j + 1)) =
        (j + 1) * (j * Q * s - 1) := by
      have hjQs : 1 ≤ j * Q * s := by nlinarith
      zify [hbig.le, hjQs]
      dsimp [s]; ring
    have hP'1_eq : (j * (j + 1) * Q) * t + (j * (j + 1) * Q - (j + 1)) + 1 =
        j * ((j + 1) * Q * s - 1) := by
      have hj1Qs : 1 ≤ (j + 1) * Q * s := by nlinarith
      zify [hbig.le, hj1Qs]
      dsimp [s]; ring
    have hP'_pos : 1 ≤ (j * (j + 1) * Q) * t + (j * (j + 1) * Q - (j + 1)) := by omega
    have hle : f ((j * (j + 1) * Q) * t + (j * (j + 1) * Q - (j + 1))) ≤
        f ((j * (j + 1) * Q) * t + (j * (j + 1) * Q - (j + 1)) + 1) := by
      by_contra hlt
      exact hnotD ⟨hP'_pos, lt_of_not_ge hlt⟩
    rw [hP'1_eq, hP'_eq] at hle
    have hjQs2 : 2 ≤ j * Q * s := by nlinarith
    have hj1Qs2 : 2 ≤ (j + 1) * Q * s := by nlinarith
    have hcop1 : (j + 1).Coprime (j * Q * s - 1) :=
      coprime_sub_one_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj1_dvd j) s) (by omega)
    have hcop2 : j.Coprime ((j + 1) * Q * s - 1) :=
      coprime_sub_one_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj_dvd (j + 1)) s) (by omega)
    rw [hf (j + 1) (Nat.succ_pos j) (j * Q * s - 1) (by omega) hcop1,
      hf j hj_pos ((j + 1) * Q * s - 1) (by omega) hcop2] at hle
    linarith
  have hlower : f (k * n) - f n ≤ f (k * n * Q * s - 1) - f (n * Q * s - 1) :=
    telescope_le (g := f) (h := fun j => f (j * Q * s - 1)) (a := n) (b := k * n)
      (by nlinarith) hlower_step
  have hknQ_gt : k < k * n * Q := by nlinarith
  have hknQs_gt : k < k * n * Q * s := by nlinarith
  have hinterval : ∀ r < 2 * k,
      f ((k * n * Q * s - k) + r) ≤ f ((k * n * Q * s - k) + r + 1) := by
    intro r hr
    have hnotD : (k * n * Q) * t + (k * n * Q - k + r) ∉ D := by
      intro hmem
      exact ht3 (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr, hmem⟩)
    have hidx : (k * n * Q) * t + (k * n * Q - k + r) = (k * n * Q * s - k) + r := by
      zify [hknQ_gt.le, hknQs_gt.le]; dsimp [s]; ring
    have hpos : 1 ≤ (k * n * Q) * t + (k * n * Q - k + r) := by omega
    have hle : f ((k * n * Q) * t + (k * n * Q - k + r)) ≤
        f ((k * n * Q) * t + (k * n * Q - k + r) + 1) := by
      by_contra hlt
      exact hnotD ⟨hpos, lt_of_not_ge hlt⟩
    rwa [hidx] at hle
  have hmono := monotone_on_interval_of_no_descents hinterval
  have hbridge1 : f (k * n * Q * s - k) ≤ f (k * n * Q * s + 1) := by
    have h := hmono 0 (k + 1) (by omega) (by omega)
    simpa [show (k * n * Q * s - k) + (k + 1) = k * n * Q * s + 1 by omega] using h
  have hbridge2 : f (k * n * Q * s - 1) ≤ f (k * n * Q * s + k) := by
    have h := hmono (k - 1) (2 * k) (by omega) le_rfl
    simpa [show (k * n * Q * s - k) + (k - 1) = k * n * Q * s - 1 by omega,
      show (k * n * Q * s - k) + 2 * k = k * n * Q * s + k by omega] using h
  have hk_dvd : k ∣ Q := Nat.dvd_factorial (by omega) (by nlinarith)
  have hnQs2 : 2 ≤ n * Q * s := by nlinarith
  have hcop_sub : k.Coprime (n * Q * s - 1) :=
    coprime_sub_one_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk_dvd n) s) (by omega)
  have hcop_add : k.Coprime (n * Q * s + 1) :=
    coprime_add_one_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk_dvd n) s)
  have hmul_sub : k * n * Q * s - k = k * (n * Q * s - 1) := by
    zify [hknQs_gt.le, (show 1 ≤ n * Q * s by omega)]; ring
  have hmul_add : k * n * Q * s + k = k * (n * Q * s + 1) := by ring
  rw [hmul_sub, hf k (by omega) (n * Q * s - 1) (by omega) hcop_sub] at hbridge1
  rw [hmul_add, hf k (by omega) (n * Q * s + 1) (Nat.succ_pos _) hcop_add] at hbridge2
  have hnQ_gt1 : 1 < n * Q := by nlinarith
  have hj1 : f (n * Q * s) - f (n * Q * s - 1) < ε := by
    have heq1 : (n * Q) * t + (n * Q - 1) = n * Q * s - 1 := by
      zify [hnQ_gt1.le, (show 1 ≤ n * Q * s by omega)]; dsimp [s]; ring
    have heq2 : (n * Q) * t + (n * Q - 1) + 1 = n * Q * s := by
      zify [hnQ_gt1.le]; dsimp [s]; ring
    by_contra hge
    apply ht4
    refine ⟨by omega, ?_⟩
    rw [heq2, heq1]
    exact le_of_not_gt hge
  have hj2 : f (n * Q * s + 1) - f (n * Q * s) < ε := by
    have heq1 : (n * Q) * t + n * Q = n * Q * s := by dsimp [s]; ring
    by_contra hge
    apply ht5
    refine ⟨by omega, ?_⟩
    rw [heq1]
    exact le_of_not_gt hge
  rw [abs_lt]
  constructor <;> linarith

private lemma completely_additive_of_density_zero_jumps (f : ℕ → ℝ)
    (hf : ∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b)
    (hd : {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0)
    (hu : ∀ ε : ℝ, 0 < ε → {n | 1 ≤ n ∧ ε ≤ f (n + 1) - f n}.HasDensity 0) :
    ∀ᵉ (a > 0) (b > 0), f (a * b) = f a + f b := by
  have hf1 : f 1 = 0 := by
    have h11 := hf 1 (by omega) 1 (by omega) (by decide)
    linarith
  intro a ha b hb
  by_cases ha1 : a = 1
  · subst ha1
    simp [hf1]
  · have ha2 : 2 ≤ a := by omega
    by_contra hne
    have hpos : 0 < |f (a * b) - (f a + f b)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlt := abs_sub_mul_le_oscillation f hf hd ha2 hb (hu _ (half_pos hpos))
    linarith

-- ============================================================================
-- Section 4: Reduction hypotheses and main theorem
-- ============================================================================

/-- Density-0 descents force density-0 large upward jumps for any additive function. -/
def H1 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∀ ε : ℝ, 0 < ε → {n | 1 ≤ n ∧ ε ≤ f (n + 1) - f n}.HasDensity 0

/-- Completely additive functions with density-0 descents and density-0 upward jumps satisfy
`0 ≤ f 2`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    (∀ ε : ℝ, 0 < ε → {n | 1 ≤ n ∧ ε ≤ f (n + 1) - f n}.HasDensity 0) →
    0 ≤ f 2

/-- Doubling form of odd steps (`f (2 * m - 1) ≤ f 2 + f m` for `2 ≤ m`) for completely additive
functions with density-0 jumps and `0 ≤ f 2`. -/
def H3 : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    (∀ ε : ℝ, 0 < ε → {n | 1 ≤ n ∧ ε ≤ f (n + 1) - f n}.HasDensity 0) →
    0 ≤ f 2 →
    ∀ m : ℕ, 2 ≤ m → f (2 * m - 1) ≤ f 2 + f m

theorem main : H1 → H2 → H3 → OMA.R_Erdos1122_erdos_1122_R1_H2_R2.H2 := by
  intro h1 h2 h3 f hf hd
  have hu := h1 f hf hd
  have hca := completely_additive_of_density_zero_jumps f hf hd hu
  have hf2 : 0 ≤ f 2 := h2 f hca hd hu
  refine ⟨hf2, ?_⟩
  intro n hn hodd
  rcases hodd with ⟨k, rfl⟩
  have hm : 2 ≤ k + 1 := by omega
  have hstep := h3 f hca hd hu hf2 (k + 1) hm
  have heq1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have heq2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [heq1] at hstep
  have hmul : f (2 * k + 1 + 1) = f 2 + f (k + 1) := by
    rw [← heq2]
    exact hca 2 (by omega) (k + 1) (by omega)
  linarith

end OMA.R_Erdos1122_erdos_1122_R1_H2_R2_H2_R1
