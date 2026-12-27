import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Cubing is surjective on the torsion units of the specified quadratic fields. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1

-- The quadratic field coordinate lemmas follow the ancestor reduction.

private lemma rat_sq_ne_of_squarefree {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1) (r : ℚ) :
    r ^ 2 ≠ (m : ℚ) := by
  intro hr
  have hden : r.den ≠ 0 := r.den_ne_zero
  have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = (m : ℚ) := by rwa [Rat.num_div_den]
  have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
  have hmul : (r.num : ℚ) ^ 2 = (m : ℚ) * (r.den : ℚ) ^ 2 := by
    field_simp [hdenQ] at hq; linarith
  have hint : r.num ^ 2 = m * (r.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have hdvd : r.den ∣ r.num.natAbs ^ 2 := by
    have h1 : ((r.den : ℤ)) ∣ r.num ^ 2 := ⟨m * r.den, by linarith⟩
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ 2) := (r.reduced.symm).pow_right 2
  have hden1 : r.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1] at hint
  simp only [Nat.cast_one, one_pow, mul_one] at hint
  have hu : IsUnit r.num := hm r.num ⟨1, by linarith⟩
  have habs : r.num.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
  have hr2 : r.num ^ 2 = 1 := by
    rcases Int.natAbs_eq r.num with h | h <;> rw [h, habs] <;> norm_num
  omega

private lemma adjoinRoot_quad_rep {K : Type*} [Field K] (a : K)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C a))]
    (z : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) :
    ∃ x y : K, z = algebraMap K _ x + algebraMap K _ y * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C a) := by
  have hne : Polynomial.X ^ 2 - Polynomial.C a ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) a
  let pb := AdjoinRoot.powerBasis hne
  let c := pb.basis.repr z
  have hdim : pb.dim = 2 := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C]
  refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
  have hsum := (pb.basis.sum_repr z).symm
  rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin pb.dim) (⟨1, by omega⟩ : Fin pb.dim)
    (by intro h; have := congrArg Fin.val h; simp at this)
    (fun i hi => by
      exfalso
      have hlt : i.1 < 2 := by have := i.2; omega
      have h0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h => hi.2 (Fin.ext h)
      omega)] at hsum
  have h0 : pb.basis ⟨0, by omega⟩ = 1 := by simp [pb.basis_eq_pow]
  have h1 : pb.basis ⟨1, by omega⟩ = AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C a) := by
    simp [pb.basis_eq_pow, pb]
  rw [h0, h1] at hsum
  simpa [Algebra.smul_def] using hsum

private lemma eq_neg_three_of_rat_square_mul {m : ℤ} (hm : Squarefree m) (b : ℚ)
    (h : b ^ 2 * (m : ℚ) = -3) : m = -3 := by
  have hden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_ne_zero
  have hq : ((b.num : ℚ) / (b.den : ℚ)) ^ 2 * (m : ℚ) = -3 := by
    rwa [Rat.num_div_den]
  have hmul : (b.num : ℚ) ^ 2 * (m : ℚ) = -3 * (b.den : ℚ) ^ 2 := by
    field_simp [hden] at hq
    linarith
  have hint : b.num ^ 2 * m = -3 * (b.den : ℤ) ^ 2 := by exact_mod_cast hmul
  have habs : b.num.natAbs ^ 2 * m.natAbs = 3 * b.den ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
  have hdvd : b.den ^ 2 ∣ b.num.natAbs ^ 2 * m.natAbs := ⟨3, by rw [habs, mul_comm]⟩
  have hcop := b.reduced.symm.pow_left 2 |>.pow_right 2
  have hden_unit := (Int.squarefree_natAbs.mpr hm) b.den
    (by simpa [pow_two] using hcop.dvd_of_dvd_mul_left hdvd)
  have hden1 : b.den = 1 := Nat.isUnit_iff.mp hden_unit
  rw [hden1] at habs hint
  norm_num at habs hint
  have hnum_dvd : b.num.natAbs * b.num.natAbs ∣ 3 :=
    ⟨m.natAbs, by simpa [pow_two] using habs.symm⟩
  have hnum1 : b.num.natAbs = 1 :=
    Nat.isUnit_iff.mp (Nat.prime_three.squarefree _ hnum_dvd)
  have hnum_sq : b.num ^ 2 = 1 := by
    rcases Int.natAbs_eq b.num with h | h <;> rw [h, hnum1] <;> norm_num
  simpa [hnum_sq] using hint

private lemma quad_no_sqrt_neg_three {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1) (hm3 : m ≠ -3)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    ∀ r : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)), r ^ 2 ≠ -3 := by
  let F := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  let α : F := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  have hα2 : α ^ 2 = (m : F) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      sub_eq_zero] at h
    simpa [α] using h
  intro r hr
  rcases adjoinRoot_quad_rep (m : ℚ) r with ⟨a, b, rfl⟩
  change (algebraMap ℚ F a + algebraMap ℚ F b * α) ^ 2 = -3 at hr
  have hα_not_rat : ∀ q : ℚ, α ≠ algebraMap ℚ F q := by
    intro q hq
    have hq2 : q ^ 2 = (m : ℚ) := by
      apply (algebraMap ℚ F).injective
      rw [map_pow, ← hq, hα2]
      exact (map_intCast (algebraMap ℚ F) m).symm
    exact rat_sq_ne_of_squarefree hm hm1 q hq2
  have hexp : (algebraMap ℚ F a + algebraMap ℚ F b * α) ^ 2 =
      algebraMap ℚ F (a ^ 2 + b ^ 2 * (m : ℚ)) + algebraMap ℚ F (2 * a * b) * α := by
    simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat]
    linear_combination (algebraMap ℚ F b) ^ 2 * hα2
  rw [hexp] at hr
  have h2ab : 2 * a * b = 0 := by
    by_contra hne0
    have hneF : algebraMap ℚ F (2 * a * b) ≠ 0 := (map_ne_zero (algebraMap ℚ F)).mpr hne0
    have hα_eq : α = algebraMap ℚ F ((-3 - (a ^ 2 + b ^ 2 * (m : ℚ))) / (2 * a * b)) := by
      apply mul_left_cancel₀ hneF
      rw [← map_mul, mul_div_cancel₀ _ hne0, map_sub, map_neg, map_ofNat]
      linear_combination hr
    exact hα_not_rat _ hα_eq
  have hab : a = 0 ∨ b = 0 := by
    rcases mul_eq_zero.mp h2ab with h2a | hb
    · left; linarith
    · right; exact hb
  rcases hab with rfl | rfl
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero, zero_mul, map_zero,
      add_zero] at hr
    have hbm : b ^ 2 * (m : ℚ) = -3 := by
      apply (algebraMap ℚ F).injective
      rw [hr, map_neg, map_ofNat]
    exact hm3 (eq_neg_three_of_rat_square_mul hm b hbm)
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, mul_zero, map_zero] at hr
    have ha2 : a ^ 2 = -3 := by
      apply (algebraMap ℚ F).injective
      rw [hr, map_neg, map_ofNat]
    linarith [sq_nonneg a]

theorem cube_torsion : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  classical
  intro m hm hm1 hm3 hirr
  letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := ⟨hirr⟩
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))
  let U := (NumberField.RingOfIntegers K)ˣ
  let T := NumberField.Units.torsion K
  intro ζ hζ
  have hroot : ∀ x : K, x ^ 3 = 1 → x = 1 := by
    intro x hx
    have hfactor : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    · exact False.elim (quad_no_sqrt_neg_three hm hm1 hm3 (2 * x + 1)
        (by linear_combination 4 * h))
  let f : U →* Kˣ := Units.map (algebraMap (NumberField.RingOfIntegers K) K)
  have hf : Function.Injective f := by
    intro a b hab
    apply Units.ext
    exact NumberField.RingOfIntegers.coe_injective (congrArg Units.val hab)
  let cube : T →* T := powMonoidHom 3
  have hcube : Function.Injective cube := by
    apply (injective_iff_map_eq_one cube).mpr
    intro a ha
    have ha' : (a.1 : U) ^ 3 = 1 := congrArg Subtype.val ha
    have haK : ((f a.1 : Kˣ) : K) ^ 3 = 1 := by
      have hmap := congrArg (fun u : U => ((f u : Kˣ) : K)) ha'
      simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using hmap
    apply Subtype.ext
    change a.1 = (1 : U)
    apply hf
    rw [map_one]
    exact Units.ext (hroot _ haK)
  letI : FiniteDimensional ℚ K :=
    (AdjoinRoot.powerBasis (Polynomial.X_pow_sub_C_ne_zero (by norm_num) (m : ℚ))).finite
  letI : NumberField K := ⟨⟩
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hcube (⟨ζ, hζ⟩ : T)
  exact ⟨w.1, congrArg Subtype.val hw⟩

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1.cube_torsion
