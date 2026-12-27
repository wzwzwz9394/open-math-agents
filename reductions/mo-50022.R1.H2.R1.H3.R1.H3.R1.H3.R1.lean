import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def Witness (p : Polynomial ℤ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ p ∣ 1 - ∑ i ∈ s, X ^ i

private def AperiodicUnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
    ∀ n : ℕ, 0 < n → z ^ n ≠ 1

private def period (p : Polynomial ℤ) : ℕ := (2 * p.natDegree + 1).factorial

private def BoundedUnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧ z ^ period p ≠ 1

private def RootBounds (p : Polynomial ℤ) : Prop :=
  (∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2) ∧
  (∀ r : ℝ, 0 < r → p.eval₂ (Int.castRingHom ℝ) r = 0 →
    r ≤ 1 ∧ ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → r ≤ ‖z‖) ∧
  (∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
    ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → ‖z‖ < 1 →
      ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1))

private theorem sum_powers_of_root {K : Type*} [CommRing K] (f : ℤ →+* K)
    {p : Polynomial ℤ} {s : Finset ℕ} (hd : p ∣ 1 - ∑ i ∈ s, X ^ i)
    {z : K} (hz : p.eval₂ f z = 0) :
    ∑ i ∈ s, z ^ i = 1 := by
  have he := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f z hd hz
  simp only [eval₂_sub, eval₂_one, eval₂_finsetSum, eval₂_pow, eval₂_X] at he
  exact (sub_eq_zero.mp he).symm

private theorem norm_sum_lower {s : Finset ℕ} (hs : s.Nonempty) (hzero : 0 ∉ s)
    {z : ℂ} (he : ∑ i ∈ s, z ^ i = 1) : 1 / 2 < ‖z‖ := by
  by_contra! hz
  let m := s.max' hs
  have hsub : insert 0 s ⊆ Finset.range (m + 1) := by
    intro i hi
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · exact Nat.lt_succ_of_le (Finset.le_max' s i hi)
  have hnorm : (1 : ℝ) ≤ ∑ i ∈ s, ‖z‖ ^ i := by
    have h := norm_sum_le s (fun i => z ^ i)
    simpa only [he, norm_one, norm_pow] using h
  have hhalf : (∑ i ∈ s, ‖z‖ ^ i) ≤ ∑ i ∈ s, (1 / 2 : ℝ) ^ i :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg z) hz i
  have hrange : (∑ i ∈ insert 0 s, (1 / 2 : ℝ) ^ i) ≤
      ∑ i ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  rw [Finset.sum_insert hzero, pow_zero] at hrange
  have hgeom := geom_sum_mul_neg (1 / 2 : ℝ) (m + 1)
  have hpos : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
  linarith

private theorem norm_sum_upper {s : Finset ℕ} (hs : s.Nonempty) (hzero : 0 ∉ s)
    {z : ℂ} (he : ∑ i ∈ s, z ^ i = 1) : ‖z‖ < 2 := by
  by_contra! hz
  let m := s.max' hs
  have hm : m ∈ s := s.max'_mem hs
  have hsum : z ^ m + ∑ i ∈ s.erase m, z ^ i = 1 := by
    rw [Finset.add_sum_erase _ _ hm, he]
  have hzpow : z ^ m = 1 - ∑ i ∈ s.erase m, z ^ i := eq_sub_of_add_eq hsum
  have hnorm : ‖z‖ ^ m ≤ 1 + ∑ i ∈ s.erase m, ‖z‖ ^ i := by
    rw [← norm_pow, hzpow]
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖∑ i ∈ s.erase m, z ^ i‖ := norm_sub_le _ _
      _ ≤ _ := by
        simp only [norm_one, add_le_add_iff_left, ← norm_pow]
        exact norm_sum_le _ _
  have hsub : insert 0 (s.erase m) ⊆ Finset.range m := by
    intro i hi
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Nat.pos_of_ne_zero (fun h => hzero (h ▸ hm))
    · obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      exact lt_of_le_of_ne (Finset.le_max' s i hi) hne
  have h0 : 0 ∉ s.erase m := fun h => hzero (Finset.mem_of_mem_erase h)
  have hrange : (∑ i ∈ insert 0 (s.erase m), ‖z‖ ^ i) ≤
      ∑ i ∈ Finset.range m, ‖z‖ ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  rw [Finset.sum_insert h0, pow_zero] at hrange
  have hgeom := geom_sum_mul ‖z‖ m
  have hnon : 0 ≤ ∑ i ∈ Finset.range m, ‖z‖ ^ i :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hmul : (∑ i ∈ Finset.range m, ‖z‖ ^ i) ≤
      (∑ i ∈ Finset.range m, ‖z‖ ^ i) * (‖z‖ - 1) := by
    calc
      _ = (∑ i ∈ Finset.range m, ‖z‖ ^ i) * 1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hnon
  linarith

private theorem witness_root_bounds {p : Polynomial ℤ} (hw : Witness p) : RootBounds p := by
  obtain ⟨s, hs, hzero, hd⟩ := hw
  constructor
  · intro z hz
    have he := sum_powers_of_root (Int.castRingHom ℂ) hd hz
    exact ⟨norm_sum_lower hs hzero he, norm_sum_upper hs hzero he⟩
  constructor
  · intro r hr hz
    have he := sum_powers_of_root (Int.castRingHom ℝ) hd hz
    obtain ⟨j, hj⟩ := hs
    have hj0 : j ≠ 0 := fun h => hzero (h ▸ hj)
    constructor
    · by_contra! h
      have hj' := one_lt_pow₀ h hj0
      have hle : r ^ j ≤ ∑ i ∈ s, r ^ i :=
        Finset.single_le_sum (fun i _ => pow_nonneg hr.le i) hj
      linarith
    · intro z hz
      by_contra! h
      have hnorm := norm_sum_le s (fun i => z ^ i)
      rw [sum_powers_of_root (Int.castRingHom ℂ) hd hz, norm_one] at hnorm
      simp only [norm_pow] at hnorm
      have hlt : (∑ i ∈ s, ‖z‖ ^ i) < ∑ i ∈ s, r ^ i := by
        apply Finset.sum_lt_sum
        · intro i _
          exact pow_le_pow_left₀ (norm_nonneg z) h.le i
        · exact ⟨j, hj, pow_lt_pow_left₀ h (norm_nonneg z) hj0⟩
      linarith
  · intro k
    let t := s.filter (fun i => i ≤ k)
    let u := s.filter (fun i => ¬ i ≤ k)
    refine ⟨t, ?_, fun h => hzero (Finset.mem_filter.mp h).1, ?_⟩
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
    · intro z hz hzlt
      have he := sum_powers_of_root (Int.castRingHom ℂ) hd hz
      have hsplit : (∑ i ∈ t, z ^ i) + (∑ i ∈ u, z ^ i) = 1 := by
        simpa only [t, u, Finset.sum_filter_add_sum_filter_not] using he
      have htail : 1 - ∑ i ∈ t, z ^ i = ∑ i ∈ u, z ^ i := by
        rw [← hsplit]
        abel
      let m := max (s.max' hs) k
      have hu : u ⊆ Finset.Ico (k + 1) (m + 1) := by
        intro i hi
        obtain ⟨his, hik⟩ := Finset.mem_filter.mp hi
        have him : i ≤ m := (Finset.le_max' s i his).trans (le_max_left _ _)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hnorm : ‖∑ i ∈ u, z ^ i‖ ≤ ∑ i ∈ Finset.Ico (k + 1) (m + 1), ‖z‖ ^ i := by
        calc
          _ ≤ ∑ i ∈ u, ‖z ^ i‖ := norm_sum_le _ _
          _ = ∑ i ∈ u, ‖z‖ ^ i := by simp only [norm_pow]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => by positivity)
      have hmul := mul_le_mul_of_nonneg_right hnorm (sub_nonneg.mpr hzlt.le)
      rw [geom_sum_Ico_mul_neg ‖z‖ (Nat.succ_le_succ (le_max_right (s.max' hs) k))] at hmul
      rw [htail]
      exact hmul.trans (sub_le_self _ (pow_nonneg (norm_nonneg z) _))

-- A bounded test detects all periodic roots of a nonzero integer polynomial.
def H1 : Prop :=
  ∀ (p : Polynomial ℤ) (z : ℂ), p ≠ 0 → p.eval₂ (Int.castRingHom ℂ) z = 0 →
    (∃ n : ℕ, 0 < n ∧ z ^ n = 1) → z ^ (2 * p.natDegree + 1).factorial = 1

-- A failed prefix test supplies a finite length for its real algebraic test.
def H2 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ BoundedUnitRoot p ∧ ¬ RootBounds p)

-- The remaining polynomials pass the root bounds and every finite prefix test.
def H3 : Prop :=
  REPred (fun a : List ℤ =>
    let p := polynomialOfCoefficients a
    Eligible a ∧ BoundedUnitRoot p ∧ RootBounds p ∧ ¬ Witness p)

theorem aperiodic_iff_bounded {p : Polynomial ℤ} (h : H1) (hp : p ≠ 0) :
    AperiodicUnitRoot p ↔ BoundedUnitRoot p := by
  constructor
  · rintro ⟨z, hnorm, hz, hnp⟩
    exact ⟨z, hnorm, hz, hnp _ (Nat.factorial_pos _)⟩
  · rintro ⟨z, hnorm, hz, hnp⟩
    exact ⟨z, hnorm, hz, fun n hn he => hnp (h p z hp hz ⟨n, hn, he⟩)⟩

private theorem eligible_ne_zero {a : List ℤ} (h : Eligible a) :
    polynomialOfCoefficients a ≠ 0 := by
  intro hp
  have hl : (polynomialOfCoefficients a).leadingCoeff = listLeading a :=
    OMA.R_mo_50022_R1_H2_R1.leading_coeff_list a
  have hs : listLeading a = 1 ∨ listLeading a = -1 := h.1.2
  rw [← hl, hp, leadingCoeff_zero] at hs
  norm_num at hs

theorem main : H1 → H2 → H3 → OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro hperiod hfail hrest
  unfold H2 REPred at hfail
  unfold H3 REPred at hrest
  obtain ⟨_, hf, he⟩ := Partrec.merge' hfail hrest
  change REPred (fun a : List ℤ =>
    Eligible a ∧ AperiodicUnitRoot (polynomialOfCoefficients a) ∧
    ¬ Witness (polynomialOfCoefficients a))
  refine hf.dom_re.of_eq fun a => ?_
  have dom (p : Prop) : (Part.assert p (fun _ => Part.some ())).Dom ↔ p :=
    ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩
  rw [(he a).2, dom, dom]
  constructor
  · rintro (⟨ha, hb, hn⟩ | ⟨ha, hb, _, hn⟩)
    · exact ⟨ha, (aperiodic_iff_bounded hperiod (eligible_ne_zero ha)).2 hb,
        fun hw => hn (witness_root_bounds hw)⟩
    · exact ⟨ha, (aperiodic_iff_bounded hperiod (eligible_ne_zero ha)).2 hb, hn⟩
  · rintro ⟨ha, hu, hn⟩
    have hb := (aperiodic_iff_bounded hperiod (eligible_ne_zero ha)).1 hu
    by_cases hs : RootBounds (polynomialOfCoefficients a)
    · exact Or.inr ⟨ha, hb, hs, hn⟩
    · exact Or.inl ⟨ha, hb, hs⟩

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1
