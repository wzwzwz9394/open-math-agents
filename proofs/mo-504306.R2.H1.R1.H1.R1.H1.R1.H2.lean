import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open scoped Polynomial BigOperators
open Polynomial

namespace OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H2

private theorem monic_irreducible_factors (f : ℤ[X]) (hf : f.Monic) :
    ∃ fs : List ℤ[X], fs.prod = f ∧ fs.length ≤ f.natDegree ∧
      ∀ g ∈ fs, g.Monic ∧ Irreducible g ∧ g.natDegree ≤ f.natDegree := by
  classical
  by_cases h1 : f = 1
  · exact ⟨[], by simp [h1]⟩
  by_cases hi : Irreducible f
  · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero (by simpa [hf.natDegree_eq_zero] using h1)
    refine ⟨[f], by simp, hpos, ?_⟩
    simp [hf, hi]
  have hn := mt (irreducible_of_monic hf h1).2 hi
  push Not at hn
  obtain ⟨g, h, hg, hh, hgh, hg1, hh1⟩ := hn
  have hdg : 0 < g.natDegree := Nat.pos_of_ne_zero (by simpa [hg.natDegree_eq_zero] using hg1)
  have hdh : 0 < h.natDegree := Nat.pos_of_ne_zero (by simpa [hh.natDegree_eq_zero] using hh1)
  have hd : g.natDegree + h.natDegree = f.natDegree := by
    rw [← hgh, hg.natDegree_mul hh]
  have hglt : g.natDegree < f.natDegree := by omega
  have hhlt : h.natDegree < f.natDegree := by omega
  obtain ⟨gs, hgs, hgslen, hgsm⟩ := monic_irreducible_factors g hg
  obtain ⟨hs, hhs, hhslen, hhsm⟩ := monic_irreducible_factors h hh
  refine ⟨gs ++ hs, by simpa [hgs, hhs] using hgh, by simp only [List.length_append]; omega, ?_⟩
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · exact ⟨(hgsm k hk).1, (hgsm k hk).2.1, (hgsm k hk).2.2.trans hglt.le⟩
  · exact ⟨(hhsm k hk).1, (hhsm k hk).2.1, (hhsm k hk).2.2.trans hhlt.le⟩
termination_by f.natDegree

private def height (f : ℤ[X]) : ℕ :=
  max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))

private theorem coeff_le_height (f : ℤ[X]) {j : ℕ} (hj : j ≤ 2) :
    (f.coeff j).natAbs ≤ height f := by
  interval_cases j <;> simp only [height, le_max_iff] <;> tauto

private theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem height_mul (f g : ℤ[X]) : height (f * g) ≤ 4 * height f * height g := by
  have hf : 1 ≤ height f := le_max_left _ _
  have hg : 1 ≤ height g := le_max_left _ _
  have hcoeff (j : ℕ) (hj : j ≤ 2) : ((f*g).coeff j).natAbs ≤ 4 * height f * height g := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply (natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ k ∈ Finset.range (j+1), height f * height g := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ 2 := by have := Finset.mem_range.mp hk; omega
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (coeff_le_height f hk') (coeff_le_height g (by omega))
      _ = (j+1) * (height f * height g) := by simp
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hpos : 1 ≤ 4 * height f * height g :=
    Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by decide +kernel) hf) hg
  simp only [height, max_le_iff]
  exact ⟨hpos, hcoeff 2 (by decide +kernel),
    hcoeff 1 (by decide +kernel), hcoeff 0 (by decide +kernel)⟩

private theorem height_list_prod (fs : List ℤ[X]) :
    height fs.prod ≤ 4 ^ fs.length * (fs.map height).prod := by
  induction fs with
  | nil => simp [height, Polynomial.coeff_one]
  | cons f fs ih =>
    simp only [List.prod_cons, List.map_cons, List.length_cons, pow_succ]
    calc
      _ ≤ 4 * height f * height fs.prod := height_mul _ _
      _ ≤ 4 * height f * (4 ^ fs.length * (fs.map height).prod) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem root_count_one {p : ℕ} [Fact p.Prime] (P : Cubic ℤ)
    (ha : P.a = 1) (hdisc : ¬ p ∣ P.discr.natAbs) (x : ZMod p) :
    ((P.toPoly.map (Int.castRingHom (ZMod p))).roots).count x ≤ 1 := by
  classical
  let Q := P.map (Int.castRingHom (ZMod p))
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hQa : Q.a ≠ 0 := by simp [Q, Cubic.map, ha]
  have hs : (Q.toPoly.map φ).Splits := IsAlgClosed.splits _
  have hd : Q.discr ≠ 0 := by
    have hd' : (P.discr : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    convert hd' using 1
    simp [Q, Cubic.map, Cubic.discr]
  have hn : (Q.toPoly.map φ).roots.Nodup :=
    by simpa only [Cubic.map_roots] using (Cubic.discr_ne_zero_iff_roots_nodup hQa hs).mp hd
  have hn' := Multiset.nodup_of_le
    (Polynomial.map_roots_le_of_injective Q.toPoly (RingHom.injective φ)) hn
  rw [← Cubic.map_toPoly]
  change (Q.toPoly.roots.count x) ≤ 1
  exact Multiset.nodup_iff_count_le_one.mp ((Multiset.nodup_map_iff_of_injective
    (RingHom.injective φ)).mp hn') x


private noncomputable def rootCount (f : ℤ[X]) (p : ℕ) (x : ℤ) : ℕ := by
  classical
  exact if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p)
  else 0

private noncomputable def weight (z : Fin 49 → ℤ) (f : ℤ[X]) (i : Fin 49) (p : ℕ) : ℕ := by
  classical
  exact if Function.Injective (fun j => (z j : ZMod p)) then
    p ^ rootCount f p (z i)
  else 1

private noncomputable def weightedProduct (z : Fin 49 → ℤ) (f : ℤ[X]) : ℕ :=
  ∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors, weight z f i p

private theorem weight_eq_one_of_not_mem (z : Fin 49 → ℤ) {f : ℤ[X]} (hf : f.Monic)
    {i : Fin 49} (he : f.eval (z i) ≠ 0) {p : ℕ}
    (hp : p ∉ (f.eval (z i)).natAbs.primeFactors) :
    weight z f i p = 1 := by
  classical
  have hzero : rootCount f p (z i) = 0 := by
    unfold rootCount
    split
    next hprime =>
      letI : Fact p.Prime := ⟨hprime⟩
      apply Multiset.count_eq_zero_of_notMem
      rw [Polynomial.mem_roots (hf.map _).ne_zero]
      intro hroot
      have hcast : (↑(f.eval (z i)) : ZMod p) = 0 := by
        change (Int.castRingHom (ZMod p)) (f.eval (z i)) = 0
        rw [← eval_map_apply]
        exact hroot
      exact hp (Nat.mem_primeFactors.mpr ⟨hprime,
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast),
        Int.natAbs_ne_zero.mpr he⟩)
    · rfl
  simp [weight, hzero]

private theorem weight_mul (z : Fin 49 → ℤ) {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (i : Fin 49) (p : ℕ) : weight z (f * g) i p = weight z f i p * weight z g i p := by
  classical
  have hc : rootCount (f*g) p (z i) = rootCount f p (z i) + rootCount g p (z i) := by
    unfold rootCount
    by_cases hprime : p.Prime
    · letI : Fact p.Prime := ⟨hprime⟩
      rw [dif_pos hprime, dif_pos hprime, dif_pos hprime, Polynomial.map_mul,
        Polynomial.roots_mul (mul_ne_zero (hf.map _).ne_zero (hg.map _).ne_zero),
        Multiset.count_add]
    · simp [hprime]
  by_cases hz : Function.Injective (fun j => (z j : ZMod p))
  · simp [weight, hz, hc, pow_add]
  · simp [weight, hz]

private theorem weightedProduct_mul (z : Fin 49 → ℤ) {f g : ℤ[X]}
    (hf : f.Monic) (hg : g.Monic)
    (hfe : ∀ i, f.eval (z i) ≠ 0) (hge : ∀ i, g.eval (z i) ≠ 0) :
    weightedProduct z (f*g) = weightedProduct z f * weightedProduct z g := by
  classical
  unfold weightedProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval_mul, Int.natAbs_mul, Nat.primeFactors_mul
    (Int.natAbs_ne_zero.mpr (hfe i)) (Int.natAbs_ne_zero.mpr (hge i))]
  let A := (f.eval (z i)).natAbs.primeFactors
  let B := (g.eval (z i)).natAbs.primeFactors
  change (∏ p ∈ A ∪ B, weight z (f*g) i p) = _
  simp_rw [weight_mul z hf hg]
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact (Finset.prod_subset Finset.subset_union_left
      (fun p _ hp => weight_eq_one_of_not_mem z hf (hfe i) hp)).symm
  · exact (Finset.prod_subset Finset.subset_union_right
      (fun p _ hp => weight_eq_one_of_not_mem z hg (hge i) hp)).symm

private theorem weightedProduct_list (z : Fin 49 → ℤ) (fs : List ℤ[X])
    (hf : ∀ f ∈ fs, f.Monic) (he : ∀ i, fs.prod.eval (z i) ≠ 0) :
    (fs.map (weightedProduct z)).prod = weightedProduct z fs.prod := by
  induction fs with
  | nil => simp [weightedProduct]
  | cons f fs ih =>
    have hmon : fs.prod.Monic := by
      simpa using monic_multiset_prod_of_monic (fs : Multiset ℤ[X]) id
        (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    have hh (i : Fin 49) : (f.eval (z i)) * fs.prod.eval (z i) ≠ 0 := by simpa using he i
    simp only [List.prod_cons, List.map_cons]
    rw [ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (fun i => right_ne_zero_of_mul (hh i))]
    exact (weightedProduct_mul z (hf _ List.mem_cons_self) hmon
      (fun i => left_ne_zero_of_mul (hh i)) (fun i => right_ne_zero_of_mul (hh i))).symm


private noncomputable def simpleProduct (z : Fin 49 → ℤ) (P : Cubic ℤ) : ℕ := by
  classical
  exact ∏ i, ∏ p ∈ (P.toPoly.eval (z i)).natAbs.primeFactors,
    if ¬ p ∣ P.discr.natAbs ∧ Function.Injective (fun j => (z j : ZMod p)) then p else 1

private noncomputable def correction (z : Fin 49 → ℤ) (P : Cubic ℤ) : ℕ := by
  classical
  exact ∏ p ∈ P.discr.natAbs.primeFactors,
    if Function.Injective (fun j => (z j : ZMod p)) then
      p ^ (∑ i, rootCount P.toPoly p (z i))
    else 1

private theorem weightedProduct_le (z : Fin 49 → ℤ) (P : Cubic ℤ)
    (ha : P.a = 1) (hm : P.toPoly.Monic) (hd : P.discr ≠ 0)
    (he : ∀ i, P.toPoly.eval (z i) ≠ 0) :
    weightedProduct z P.toPoly ≤ simpleProduct z P * correction z P := by
  classical
  have hdiscn : P.discr.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hcor : correction z P =
      ∏ i, ∏ p ∈ P.discr.natAbs.primeFactors, weight z P.toPoly i p := by
    unfold correction
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hz : Function.Injective (fun j => (z j : ZMod p))
    · simp only [weight, if_pos hz, Finset.prod_pow_eq_pow_sum]
    · simp [weight, hz]
  unfold weightedProduct simpleProduct
  rw [hcor, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i _
  let A := (P.toPoly.eval (z i)).natAbs.primeFactors
  let B := P.discr.natAbs.primeFactors
  let V := weight z P.toPoly i
  have hintersection : (∏ p ∈ B, V p) =
      ∏ p ∈ A, if p ∣ P.discr.natAbs then V p else 1 := by
    rw [← Finset.prod_filter]
    symm
    apply Finset.prod_subset
    · intro p hp
      obtain ⟨ha, hd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ha, hd, hdiscn⟩
    · intro p hp hnot
      apply weight_eq_one_of_not_mem z hm (he i)
      intro hm
      exact hnot (Finset.mem_filter.mpr ⟨hm, (Nat.mem_primeFactors.mp hp).2.1⟩)
  rw [hintersection, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  by_cases hpd : p ∣ P.discr.natAbs
  · simp [hpd, V]
  · by_cases hz : Function.Injective (fun j => (z j : ZMod p))
    · have hprime := Nat.prime_of_mem_primeFactors hp
      letI : Fact p.Prime := ⟨hprime⟩
      have hroot : rootCount P.toPoly p (z i) ≤ 1 := by
        simpa only [rootCount, dif_pos hprime] using root_count_one P ha hpd (z i : ZMod p)
      simpa [V, hpd, hz, weight] using Nat.pow_le_pow_right hprime.pos hroot
    · simp [V, hpd, hz, weight]

end OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H2

open OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1 OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro z P ha hd he
  have ha0 : P.a ≠ 0 := ha.symm ▸ one_ne_zero
  have hm : P.toPoly.Monic := by
    rw [Polynomial.Monic, Cubic.toPoly, Polynomial.leadingCoeff_cubic ha0, ha]
  have hdeg : P.toPoly.natDegree = 3 := by
    rw [Cubic.toPoly, Polynomial.natDegree_cubic ha0]
  obtain ⟨fs, hprod, hlen, hfs⟩ := monic_irreducible_factors P.toPoly hm
  rw [hdeg] at hlen
  have hme : ∀ i, fs.prod.eval (z i) ≠ 0 := by simpa only [hprod] using he
  have hfactor (f : ℤ[X]) (hf : f ∈ fs) :
      f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧ f.natDegree ≤ 3 ∧
        ∀ i, f.eval (z i) ≠ 0 := by
    refine ⟨(hfs f hf).1, ?_, (hfs f hf).2.2.trans hdeg.le, ?_⟩
    · exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hfs f hf).1.isPrimitive).mp (hfs f hf).2.1
    · intro i hzero
      have hdiv : f.eval (z i) ∣ fs.prod.eval (z i) := by
        rw [Polynomial.eval_list_prod]
        exact List.dvd_prod (List.mem_map_of_mem hf)
      exact hme i (by simpa [hzero] using hdiv)
  refine ⟨fs, hlen, hfactor, ?_, ?_⟩
  · have hheight : height P.toPoly ≤ 64 * (fs.map height).prod := by
      rw [← hprod]
      exact (height_list_prod fs).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide +kernel) hlen))
    have hh : height P.toPoly = max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs)) := by
      simp only [height, Cubic.coeff_eq_b, Cubic.coeff_eq_c, Cubic.coeff_eq_d]
    rw [← hh]
    exact hheight
  · change (fs.map (weightedProduct z)).prod ≤ simpleProduct z P * correction z P
    rw [weightedProduct_list z fs (fun f hf => (hfs f hf).1) hme, hprod]
    exact weightedProduct_le z P ha hm hd he
