import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
Specialisation of finite covers of a line.
The auxiliary variables are the coefficients of two possible monic factors.
Bounds for both coordinates are needed since the first coordinate ranges
over a rational function field of unbounded degree.
-/

noncomputable section
namespace KummerSpecialisation

open scoped nonZeroDivisors

section Transfer

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

open MvPolynomial


variable {R : Type} [CommRing R] [IsDomain R]
    {σ : Type} [Finite σ]

/-- A failed system of polynomial equations with integral coefficients over
a fixed subring of the complex numbers has a nonzero obstruction in that
subring. The chosen complex embedding is preserved. -/
private theorem obstruction (ι : R →+* Ω) (hi : Function.Injective ι)
    (I : Ideal (MvPolynomial σ R))
    (h : ∀ ψ : MvPolynomial σ R →+* Ω, ψ.comp C = ι → ¬ I ≤ RingHom.ker ψ) :
    ∃ r : R, r ≠ 0 ∧ C r ∈ I := by
  let K := FractionRing R
  letI : Algebra (MvPolynomial σ R) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  let j : K →+* Ω := IsFractionRing.lift hi
  letI : Algebra K Ω := j.toAlgebra
  let α := algebraMap (MvPolynomial σ R) (MvPolynomial σ K)
  let J := I.map α
  have hz : (1 : MvPolynomial σ K) ∈ vanishingIdeal K (zeroLocus Ω J) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    let e := aeval (R := K) x
    have he : (e.toRingHom.comp α).comp C = ι := by
      apply RingHom.ext
      intro r
      change e (α (C r)) = ι r
      rw [show α = MvPolynomial.map (algebraMap R K) from rfl, map_C, aeval_C]
      exact IsFractionRing.lift_algebraMap hi r
    exfalso
    apply h (e.toRingHom.comp α) he
    intro p hp
    exact mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem α hp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hz
  obtain ⟨n, hn⟩ := hz
  rw [one_pow] at hn
  have hj : J = ⊤ := (Ideal.eq_top_iff_one J).mpr hn
  let S : Submonoid (MvPolynomial σ R) := R⁰.map C
  have hd : ¬ Disjoint (S : Set (MvPolynomial σ R)) (I : Set (MvPolynomial σ R)) :=
    fun hh => (IsLocalization.map_algebraMap_ne_top_iff_disjoint S
      (MvPolynomial σ K) I).mpr hh hj
  obtain ⟨z, ⟨r, hr, rfl⟩, hz⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, hz⟩

/-- For algebraic coefficients the obstruction is confined to finitely
many residue characteristics, uniformly in the chosen residue field. -/
private theorem exclude_specialisation [Algebra.IsAlgebraic ℤ R]
    (ι : R →+* Ω) (hi : Function.Injective ι)
    (I : Ideal (MvPolynomial σ R))
    (h : ∀ ψ : MvPolynomial σ R →+* Ω, ψ.comp C = ι → ¬ I ≤ RingHom.ker ψ) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (ψ : MvPolynomial σ R →+* k), ¬ I ≤ RingHom.ker ψ := by
  obtain ⟨r, hr, hrI⟩ := obstruction ι hi I h
  obtain ⟨a, ha, b, hb⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) r).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hr)
  refine ⟨a.natAbs, ?_⟩
  intro q hq k _ _ ψ hψ
  have h0 : ψ (C r) = 0 := hψ hrI
  have h1 : (a : k) = 0 := by
    have he := congrArg (ψ.comp C) hb
    simpa [h0] using he
  have hdiv := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff k q a).mp h1)
  rw [Int.natAbs_natCast] at hdiv
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hq hdiv

end Transfer

open Polynomial
open scoped Polynomial.Bivariate

section Bidegree

variable {R S : Type} [CommRing R] [CommRing S]

private theorem transpose_coeff (f : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap f).coeff j).coeff i = (f.coeff i).coeff j := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [_root_.map_add, coeff_add, ha, hb]
  | monomial m a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [_root_.map_add, coeff_add, ha, hb]
    | monomial n b =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;>
        simp [coeff_monomial, hi, hj]

private theorem coeff_bound (f : R[X][Y]) (i : ℕ) :
    (f.coeff i).natDegree ≤ (Bivariate.swap f).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← transpose_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

private theorem transpose_map (φ : R →+* S) (f : R[X][Y]) :
    Bivariate.swap (f.map (mapRingHom φ)) = (Bivariate.swap f).map (mapRingHom φ) := by
  ext i j
  simp only [transpose_coeff, coeff_map, coe_mapRingHom]

private def box {d n : ℕ} (a : Fin d → Fin n → R) : R[X][Y] :=
  Y ^ d + ∑ i : Fin d, C (∑ j : Fin n, C (a i j) * X ^ j.val) * Y ^ i.val

private theorem box_map {d n : ℕ} (a : Fin d → Fin n → R) (φ : R →+* S) :
    (box a).map (mapRingHom φ) = box (fun i j => φ (a i j)) := by
  simp only [box, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_pow, map_X,
    Polynomial.map_mul, map_C, coe_mapRingHom]

private theorem box_not_unit [IsDomain R] {d n : ℕ} (hd : 0 < d) (a : Fin d → Fin n → R) :
    ¬ IsUnit (box a) := by
  intro hu
  have hc : (box a).coeff d = 1 := by
    rw [box, coeff_add, coeff_X_pow_self, finsetSum_coeff, add_eq_left]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul_X_pow, if_neg (ne_of_gt i.isLt)]
  have hb : (box a).natDegree < d := (natDegree_eq_zero_of_isUnit hu).trans_lt hd
  exact one_ne_zero (hc.symm.trans (coeff_eq_zero_of_natDegree_lt hb))

private theorem box_of_monic {f : R[X][Y]} (hf : f.Monic) {n : ℕ}
    (hn : (Bivariate.swap f).natDegree < n) :
    box (fun (i : Fin f.natDegree) (j : Fin n) => (f.coeff i.val).coeff j.val) = f := by
  unfold box
  refine Eq.trans ?_ hf.as_sum.symm
  rw [← Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * Y ^ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he := (f.coeff i.val).as_sum_range_C_mul_X_pow'
    (lt_of_le_of_lt (coeff_bound f i.val) hn)
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← he]

end Bidegree

section Specialisation

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

variable {R : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]

/-- Fixing the two positive degrees makes failure of irreducibility a
closed condition on a finite collection of coefficient variables. -/
private theorem exclude_box (ι : R →+* Ω) (hi : Function.Injective ι)
    (F : R[X][Y]) (hF : Irreducible (F.map (mapRingHom ι)))
    (d e n : ℕ) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (ρ : R →+* k), 0 < d → 0 < e →
      ∀ (a : Fin d → Fin n → k) (b : Fin e → Fin n → k),
        box a * box b ≠ F.map (mapRingHom ρ) := by
  by_cases hd : 0 < d
  · by_cases he : 0 < e
    · let σ := (Fin d × Fin n) ⊕ (Fin e × Fin n)
      let P := MvPolynomial σ R
      let c : R →+* P := MvPolynomial.C
      let A : Fin d → Fin n → P := fun i j => MvPolynomial.X (.inl (i, j))
      let B : Fin e → Fin n → P := fun i j => MvPolynomial.X (.inr (i, j))
      let D := box A * box B - F.map (mapRingHom c)
      let I := Ideal.span (Set.range fun u : ℕ × ℕ => (D.coeff u.1).coeff u.2)
      have iff_eq (k : Type) [Field k] (ψ : P →+* k) :
          I ≤ RingHom.ker ψ ↔
          box (fun i j => ψ (A i j)) * box (fun i j => ψ (B i j)) =
            F.map (mapRingHom (ψ.comp c)) := by
        have heq : I ≤ RingHom.ker ψ ↔ D.map (mapRingHom ψ) = 0 := by
          unfold I
          rw [Ideal.span_le]
          constructor
          · intro h
            ext i j
            simp only [coeff_map, coe_mapRingHom, coeff_zero]
            exact h ⟨(i,j), rfl⟩
          · intro h z hz
            obtain ⟨⟨i,j⟩, rfl⟩ := hz
            have h' := congrArg (fun f : k[X][Y] => (f.coeff i).coeff j) h
            apply (RingHom.mem_ker (f := ψ)).mpr
            simpa only [coeff_map, coe_mapRingHom, coeff_zero] using h'
        rw [heq]
        simp only [D, Polynomial.map_sub, Polynomial.map_mul, box_map,
          Polynomial.map_map, sub_eq_zero, mapRingHom_comp]
      have no : ∀ ψ : P →+* Ω, ψ.comp c = ι → ¬ I ≤ RingHom.ker ψ := by
        intro ψ hψ hI
        have h := (iff_eq Ω ψ).mp hI
        rw [hψ] at h
        exact (hF.2 h.symm).elim (box_not_unit hd _) (box_not_unit he _)
      obtain ⟨N, hN⟩ := exclude_specialisation ι hi I no
      refine ⟨N, ?_⟩
      intro q hq k _ _ ρ _ _ a b heq
      let z : σ → k := Sum.elim (fun p => a p.1 p.2) (fun p => b p.1 p.2)
      let ψ := MvPolynomial.eval₂Hom ρ z
      apply hN q hq k ψ
      apply (iff_eq k ψ).mpr
      have hc : ψ.comp c = ρ := by
        apply RingHom.ext
        exact fun _ => MvPolynomial.eval₂Hom_C _ _ _
      have ha (i j) : ψ (A i j) = a i j := MvPolynomial.eval₂Hom_X' _ _ _
      have hb (i j) : ψ (B i j) = b i j := MvPolynomial.eval₂Hom_X' _ _ _
      simpa only [hc, ha, hb] using heq
    · exact ⟨0, fun _ _ _ _ _ _ _ he' => (he he').elim⟩
  · exact ⟨0, fun _ _ _ _ _ _ hd' => (hd hd').elim⟩

/-- For a fixed monic absolutely irreducible equation over an algebraic
coefficient ring, all sufficiently large specialisations stay irreducible.
The exceptional bound is independent of the place over the rational prime. -/
theorem spread_irreducible (ι : R →+* Ω) (hi : Function.Injective ι)
    (F : R[X][Y]) (hm : F.Monic) (hF : Irreducible (F.map (mapRingHom ι))) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q]
      (ρ : R →+* k), Irreducible (F.map (mapRingHom ρ)) := by
  let n := (Bivariate.swap F).natDegree + 1
  let J := Fin (F.natDegree + 1) × Fin (F.natDegree + 1)
  choose B hB using fun i : J => exclude_box ι hi F hF i.1.val i.2.val n
  refine ⟨Finset.univ.sup B, ?_⟩
  intro q hq k _ _ ρ
  let P := F.map (mapRingHom ρ)
  have hP : P.Monic := hm.map _
  have hp : P.natDegree = F.natDegree := hm.natDegree_map _
  apply hP.irreducible_iff_natDegree.mpr
  constructor
  · intro h
    have hf : F.natDegree = 0 := hp.symm.trans (congrArg natDegree h |>.trans natDegree_one)
    have h1 : F = 1 := hm.natDegree_eq_zero.mp hf
    apply hF.not_isUnit
    rw [h1, Polynomial.map_one]
    exact isUnit_one
  intro f g hf hg heq
  by_contra hne
  obtain ⟨hd, he⟩ := not_or.mp hne
  have hdg : f.natDegree + g.natDegree = F.natDegree :=
    (hf.natDegree_mul hg).symm.trans ((congrArg natDegree heq).trans hp)
  let i : J := (⟨f.natDegree, by omega⟩, ⟨g.natDegree, by omega⟩)
  have hq' : B i < q :=
    lt_of_le_of_lt (Finset.le_sup (f := B) (Finset.mem_univ i)) hq
  have hsp : Bivariate.swap P ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).mpr hP.ne_zero
  have hsn : (Bivariate.swap P).natDegree < n := by
    unfold P
    rw [transpose_map]
    exact Nat.lt_succ_of_le natDegree_map_le
  have hsg : Bivariate.swap f * Bivariate.swap g = Bivariate.swap P := by
    rw [← _root_.map_mul, heq]
  have hfn : (Bivariate.swap f).natDegree < n :=
    lt_of_le_of_lt (natDegree_le_of_dvd ⟨_, hsg.symm⟩ hsp) hsn
  have hgn : (Bivariate.swap g).natDegree < n :=
    lt_of_le_of_lt (natDegree_le_of_dvd ⟨_, hsg.symm.trans (mul_comm _ _)⟩ hsp) hsn
  apply hB i q hq' k ρ (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he)
    (fun a b => (f.coeff a.val).coeff b.val) (fun a b => (g.coeff a.val).coeff b.val)
  rw [box_of_monic hf hfn, box_of_monic hg hgn]
  exact heq

end Specialisation

section Separation

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

variable {R : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]

/-- The new variable cannot live in a field whose degree over the line
is smaller than that of the original cover. -/
theorem no_specialised_root (ι : R →+* Ω) (hi : Function.Injective ι)
    (F : R[X][Y]) (hm : F.Monic) (hF : Irreducible (F.map (mapRingHom ι))) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q] (ρ : R →+* k)
      (T : Type) [Field T] [Algebra k[X] T] [IsFractionRing k[X] T]
      (E : Type) [Field E] [Algebra T E] [FiniteDimensional T E],
      Module.finrank T E < F.natDegree →
      ∀ z : E, aeval z ((F.map (mapRingHom ρ)).map (algebraMap k[X] T)) ≠ 0 := by
  obtain ⟨B, hB⟩ := spread_irreducible ι hi F hm hF
  refine ⟨B, ?_⟩
  intro q hq k _ _ ρ T _ _ _ E _ _ _ hd z hz
  have hp := hm.map (mapRingHom ρ)
  have hp' := (hp.irreducible_iff_irreducible_map_fraction_map (K := T)).mp (hB q hq k ρ)
  have h := minpoly.eq_of_irreducible_of_monic hp' hz (hp.map _)
  have he := congrArg Polynomial.natDegree h
  rw [hp.natDegree_map, hm.natDegree_map] at he
  exact (not_lt_of_ge (minpoly.natDegree_le (A := T) z)) (hd.trans_eq he)

end Separation
end KummerSpecialisation
end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro R Ω _ _ _ _ _ ι hi F hm hF
  exact KummerSpecialisation.no_specialised_root ι hi F hm hF
