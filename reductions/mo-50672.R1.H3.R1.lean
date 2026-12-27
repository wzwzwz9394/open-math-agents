import OMAReductions.R_mo_50672_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_50672_R1_H3_R1

open scoped BigOperators

private theorem rational_shift_one (a : ℕ → ℚ) (num den : Polynomial ℚ)
    (h : den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries) :
    ∃ r : Polynomial ℚ,
      den.toPowerSeries * PowerSeries.mk (fun n => a (n + 1)) = r.toPowerSeries := by
  let T := PowerSeries.mk (fun n => a (n + 1))
  have hsplit : PowerSeries.mk a = PowerSeries.X * T + PowerSeries.C (a 0) := by
    simpa only [PowerSeries.coeff_mk, PowerSeries.constantCoeff_mk, T] using
      PowerSeries.eq_X_mul_shift_add_const (PowerSeries.mk a)
  let P := num - den * Polynomial.C (a 0)
  have he : (P : PowerSeries ℚ) = PowerSeries.X * ((den : PowerSeries ℚ) * T) := by
    change (den : PowerSeries ℚ) * PowerSeries.mk a = (num : PowerSeries ℚ) at h
    rw [hsplit, mul_add] at h
    change ((num - den * Polynomial.C (a 0) : Polynomial ℚ) : PowerSeries ℚ) = _
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, ← h]
    ring
  have h0 : P.coeff 0 = 0 := by
    rw [← Polynomial.coeff_coe, he, PowerSeries.coeff_zero_X_mul]
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
  rw [hr, Polynomial.coe_mul, Polynomial.coe_X] at he
  exact ⟨r, (mul_left_cancel₀ PowerSeries.X_ne_zero he).symm⟩

private theorem rational_shift (a : ℕ → ℚ) (num den : Polynomial ℚ)
    (h : den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries) (k : ℕ) :
    ∃ r : Polynomial ℚ,
      den.toPowerSeries * PowerSeries.mk (fun n => a (k + n)) = r.toPowerSeries := by
  induction k with
  | zero => exact ⟨num, by simpa only [Nat.zero_add] using h⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := rational_shift_one (fun n => a (k + n)) r den hr
    have hn : (fun n => a (k + (n + 1))) = (fun n => a (k + 1 + n)) := by
      funext n
      congr 1
      omega
    exact ⟨r', by simpa only [Nat.succ_eq_add_one, hn] using hr'⟩

private theorem good_biUnion {α ι : Type*} (A : ι → ℕ → Set α) (s : Finset ι) :
  let Good (A : ℕ → Set α) :=
    ∃ start : ℕ, (∀ n ≥ start, (A n).Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n => ((A (start + n)).ncard : ℚ)) =
          num.toPowerSeries
  (∀ i ∈ s, Good (A i)) →
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n, Disjoint (A i n) (A j n)) →
    Good (fun n => ⋃ i ∈ s, A i n) := by
  classical
  intro Good hg hd
  have good_empty : Good (fun _ : ℕ => (∅ : Set α)) := by
    refine ⟨0, fun _ _ => Set.finite_empty, 0, 1, by simp, ?_⟩
    change ((1 : Polynomial ℚ) : PowerSeries ℚ) * _ =
      ((0 : Polynomial ℚ) : PowerSeries ℚ)
    rw [Polynomial.coe_one, one_mul, Polynomial.coe_zero]
    apply PowerSeries.ext
    intro n
    simp
  have good_union (A B : ℕ → Set α) (hA : Good A) (hB : Good B)
      (hd : ∀ n, Disjoint (A n) (B n)) : Good (fun n => A n ∪ B n) := by
    obtain ⟨a, ha, na, da, hda, hea⟩ := hA
    obtain ⟨b, hb, nb, db, hdb, heb⟩ := hB
    let k := max a b
    have hak : a ≤ k := le_max_left _ _
    have hbk : b ≤ k := le_max_right _ _
    obtain ⟨na', ha'⟩ := rational_shift _ na da hea (k - a)
    obtain ⟨nb', hb'⟩ := rational_shift _ nb db heb (k - b)
    simp only [← Nat.add_assoc, Nat.add_sub_of_le hak] at ha'
    simp only [← Nat.add_assoc, Nat.add_sub_of_le hbk] at hb'
    have hden : (da * db).coeff 0 ≠ 0 := by
      rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero hda hdb
    refine ⟨k, fun n hn => (ha n (hak.trans hn)).union (hb n (hbk.trans hn)),
      db * na' + da * nb', da * db, hden, ?_⟩
    let SA := PowerSeries.mk (fun n => ((A (k + n)).ncard : ℚ))
    let SB := PowerSeries.mk (fun n => ((B (k + n)).ncard : ℚ))
    have hs : PowerSeries.mk (fun n => (((A (k + n)) ∪ (B (k + n))).ncard : ℚ)) =
        SA + SB := by
      apply PowerSeries.ext
      intro n
      have hn : k ≤ k + n := Nat.le_add_right _ _
      rw [PowerSeries.coeff_mk, map_add, Set.ncard_union_eq (hd (k + n))
        (ha _ (hak.trans hn)) (hb _ (hbk.trans hn)), Nat.cast_add]
      simp only [SA, SB, PowerSeries.coeff_mk]
    rw [hs]
    change ((da * db : Polynomial ℚ) : PowerSeries ℚ) * (SA + SB) =
        ((db * na' + da * nb' : Polynomial ℚ) : PowerSeries ℚ)
    rw [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
      ← ha', ← hb']
    ring
  induction s using Finset.induction_on with
  | empty =>
    simpa using good_empty
  | @insert i s hi ih =>
    have hEq (n : ℕ) : (⋃ j ∈ insert i s, A j n) = A i n ∪ ⋃ j ∈ s, A j n := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨j, rfl | hj, hz⟩
        · exact Or.inl hz
        · exact Or.inr ⟨j, hj, hz⟩
      · rintro (hz | ⟨j, hj, hz⟩)
        · exact ⟨i, Or.inl rfl, hz⟩
        · exact ⟨j, Or.inr hj, hz⟩
    simp only [hEq]
    apply good_union
    · exact hg i (Finset.mem_insert_self _ _)
    · apply ih
      · exact fun j hj => hg j (Finset.mem_insert_of_mem hj)
      · exact fun a ha b hb => hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    · intro n
      refine Set.disjoint_left.mpr fun z hz ha => ?_
      simp only [Set.mem_iUnion] at ha
      obtain ⟨j, hj, hz'⟩ := ha
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      exact Set.disjoint_left.mp
        (hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hij n) hz hz'

-- Quasi-finite graph correspondence on a principal open subset of the plane.
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (f g h : MvPolynomial (Fin 2) (ZMod p)),
  let K := AlgebraicClosure (ZMod p)
  let A := K × K
  let v := fun (a : MvPolynomial (Fin 2) (ZMod p)) (z : A) =>
    MvPolynomial.aeval ![z.1, z.2] a
  let m := fun z => (v f z, v g z)
  let S : Set A := {z | v h z ≠ 0}
  let F := fun n => {z ∈ S | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
  (∀ y, {z ∈ S | m z = y}.Finite) →
    ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n => ((F (start + n)).ncard : ℚ)) =
          num.toPowerSeries

-- Quasi-finite graph correspondence on an infinite locally closed subset of a plane curve.
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (f g h : MvPolynomial (Fin 2) (ZMod p))
    (r : ℕ) (t : Fin r → MvPolynomial (Fin 2) (ZMod p)) (c : Finset (Fin r)),
  (∃ i ∈ c, t i ≠ 0) →
  let K := AlgebraicClosure (ZMod p)
  let A := K × K
  let v := fun (a : MvPolynomial (Fin 2) (ZMod p)) (z : A) =>
    MvPolynomial.aeval ![z.1, z.2] a
  let m := fun z => (v f z, v g z)
  let S : Set A := {z | (∀ i ∈ c, v (t i) z = 0) ∧ v h z ≠ 0}
  let F := fun n => {z ∈ S | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
  ¬ S.Finite →
  (∀ y, {z ∈ S | m z = y}.Finite) →
    ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n => ((F (start + n)).ncard : ℚ)) =
          num.toPowerSeries

-- Finite domains have periodic counts.
def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime],
  let K := AlgebraicClosure (ZMod p)
  ∀ (m : K × K → K × K) (S : Set (K × K)), S.Finite →
  let F := fun n => {z ∈ S | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
    ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n => ((F (start + n)).ncard : ℚ)) =
          num.toPowerSeries

theorem main : H1 → H2 → H3 → OMA.R_mo_50672_R1.H3 := by
  classical
  intro h1 h2 h3 p hp f g K v r t b
  let A := K × K
  let m := fun z => (v f z, v g z)
  let Good (F : ℕ → Set A) :=
    ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n => ((F (start + n)).ncard : ℚ)) =
          num.toPowerSeries
  let fixed (S : Set A) (n : ℕ) : Set A :=
    {z ∈ S | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
  let S : Set A := {z | b (fun i => v (t i) z = 0)}
  change (∀ y, {z ∈ S | m z = y}.Finite) → _
  intro hfib
  let C (e : Fin r → Bool) : Set A := {z | ∀ i, v (t i) z = 0 ↔ e i = true}
  have stratum (e : Fin r → Bool) :
      (∀ y, {z ∈ C e | m z = y}.Finite) → Good (fixed (C e)) := by
    let c := Finset.univ.filter (fun i => e i = true)
    let d := Finset.univ.filter (fun i => e i = false)
    let h := ∏ i ∈ d, t i
    have hz (z : A) : v h z ≠ 0 ↔ ∀ i ∈ d, v (t i) z ≠ 0 := by
      change MvPolynomial.aeval ![z.1, z.2] (∏ i ∈ d, t i) ≠ 0 ↔ _
      rw [map_prod, Finset.prod_ne_zero_iff]
    have hc (i : Fin r) : i ∈ c ↔ e i = true := by simp [c]
    have hd (i : Fin r) : i ∈ d ↔ e i = false := by simp [d]
    have he : C e =
        {z | (∀ i ∈ c, v (t i) z = 0) ∧ v h z ≠ 0} := by
      ext z
      change (∀ i, v (t i) z = 0 ↔ e i = true) ↔
        (∀ i ∈ c, v (t i) z = 0) ∧ v h z ≠ 0
      rw [hz]
      constructor
      · intro hem
        refine ⟨fun i hi => (hem i).mpr ((hc i).mp hi), fun i hi h0 => ?_⟩
        have ht := (hem i).mp h0
        simp [(hd i).mp hi] at ht
      · rintro ⟨hy, hn⟩ i
        cases ht : e i
        · simp [hn i ((hd i).mpr ht)]
        · simp [hy i ((hc i).mpr ht)]
    rw [he]
    intro hfib
    by_cases hfin : {z : A | (∀ i ∈ c, v (t i) z = 0) ∧ v h z ≠ 0}.Finite
    · exact h3 p m _ hfin
    by_cases hn : ∃ i ∈ c, t i ≠ 0
    · exact h2 p f g h r t c hn hfin hfib
    have h0 (i : Fin r) (hi : i ∈ c) : t i = 0 := by
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    have hh : {z : A | (∀ i ∈ c, v (t i) z = 0) ∧ v h z ≠ 0} =
        {z | v h z ≠ 0} := by
      ext z
      change ((∀ i ∈ c, v (t i) z = 0) ∧ v h z ≠ 0) ↔ v h z ≠ 0
      exact ⟨And.right, fun hz => ⟨fun i hi => by simp [h0 i hi, v], hz⟩⟩
    rw [hh] at hfib ⊢
    exact h1 p f g h hfib
  let E : Finset (Fin r → Bool) := Finset.univ.filter (fun e => b (fun i => e i = true))
  have hc (e : Fin r → Bool) (z : A) (hz : z ∈ C e) :
      (fun i => v (t i) z = 0) = (fun i => e i = true) :=
    funext fun i => propext (hz i)
  have hs (e : Fin r → Bool) (he : e ∈ E) : C e ⊆ S := by
    intro z hz
    change b (fun i => v (t i) z = 0)
    rw [hc e z hz]
    exact (Finset.mem_filter.mp he).2
  have hu (n : ℕ) : (⋃ e ∈ E, fixed (C e) n) = fixed S n := by
    ext z
    simp only [Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, hze, hzm⟩
      exact ⟨hs e he hze, hzm⟩
    · rintro ⟨hzs, hzm⟩
      let e : Fin r → Bool := fun i => decide (v (t i) z = 0)
      have hze : z ∈ C e := fun i => (decide_eq_true_iff).symm
      have he : e ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc e z hze ▸ hzs⟩
      exact ⟨e, he, hze, hzm⟩
  have hg : Good (fixed S) := by
    rw [show fixed S = (fun n => ⋃ e ∈ E, fixed (C e) n) from
      funext fun n => (hu n).symm]
    apply good_biUnion
    · intro e he
      exact stratum e fun y =>
        (hfib y).subset fun _ hz => ⟨hs e he hz.1, hz.2⟩
    · intro e _ e' _ hne n
      refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
      funext i
      have he := (hc e z hz.1).symm.trans (hc e' z hz'.1)
      have hh := congrFun he i
      cases h : e i <;> cases h' : e' i <;> simp_all
  obtain ⟨start, _, num, den, hden, he⟩ := hg
  exact ⟨start, num, den, hden, he⟩

end OMA.R_mo_50672_R1_H3_R1
