import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1

-- Credit: @para1lel

/-! # Disjoint power sums in intervals of fixed diameter

For fixed exponent and diameter the two hypotheses each test finitely many translations.
Unequal lengths force a linear width bound. For equal lengths Newton’s identities detect
a differing offset moment of order at most the common length. The binomial expansion then
bounds the minimum base. In both cases it divides the lowest nonzero translation coefficient.
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R2

open scoped BigOperators

namespace DistinctMoments

private theorem eq_esymm_of_eq_moments {n : ℕ} {x y : Fin n → ℤ}
    (h : ∀ r ≤ n, (∑ i, x i ^ r) = ∑ i, y i ^ r) :
    ∀ k ≤ n, MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℤ k) =
      MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) ℤ k) := by
  classical
  have newton (z : Fin n → ℤ) (k : ℕ) :
      (k : ℤ) * MvPolynomial.aeval z (MvPolynomial.esymm (Fin n) ℤ k) =
        (-1 : ℤ) ^ (k + 1) *
          ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a ↦ a.1 < k),
            (-1 : ℤ) ^ a.1 * MvPolynomial.aeval z (MvPolynomial.esymm (Fin n) ℤ a.1) *
              (∑ i, z i ^ a.2) := by
    simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
      MvPolynomial.psum, MvPolynomial.aeval_X] using
      congrArg (fun p ↦ MvPolynomial.aeval z p) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℤ k)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk0 : k = 0
    · simp [hk0]
    apply mul_left_cancel₀ (show (k : ℤ) ≠ 0 by exact_mod_cast hk0)
    rw [newton x k, newton y k]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨haSum, haLt⟩ := Finset.mem_filter.mp ha
    have haEq := Finset.HasAntidiagonal.mem_antidiagonal.mp haSum
    rw [ih a.1 haLt (by omega), h a.2 (by omega)]

/-- Tuples of the same positive length with disjoint values differ in a moment of order at most
that length. -/
theorem exists_ne_moment_of_eq_length {n : ℕ} (hn : 0 < n) (x y : Fin n → ℕ)
    (hdisj : ∀ i j, x i ≠ y j) :
    ∃ r ≤ n, (∑ i, x i ^ r) ≠ ∑ j, y j ^ r := by
  classical
  by_contra! h
  let X : Fin n → ℤ := fun i ↦ x i
  let Y : Fin n → ℤ := fun i ↦ y i
  have hEq := eq_esymm_of_eq_moments (x := X) (y := Y) (by
    intro r hr
    dsimp only [X, Y]
    exact_mod_cast h r hr)
  have hVieta (z : Fin n → ℤ) :
      (∏ i, (Polynomial.X + Polynomial.C (z i))) =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (MvPolynomial.aeval z (MvPolynomial.esymm (Fin n) ℤ j)) *
            Polynomial.X ^ (n - j) := by
    simpa only [Finset.prod_eq_multiset_prod, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      Multiset.map_map, Function.comp_apply, Multiset.card_map, ← Finset.card_def,
      Finset.card_univ, Fintype.card_fin] using
      Multiset.prod_X_add_C_eq_sum_esymm ((Finset.univ : Finset (Fin n)).val.map z)
  have hProd : (∏ i, (Polynomial.X + Polynomial.C (X i))) =
      ∏ i, (Polynomial.X + Polynomial.C (Y i)) := by
    rw [hVieta X, hVieta Y]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hEq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  let i₀ : Fin n := ⟨0, hn⟩
  have hEval : (∏ i, (-X i₀ + X i)) = ∏ i, (-X i₀ + Y i) := by
    simpa only [map_prod, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C] using congrArg (fun p ↦ Polynomial.evalRingHom (-X i₀) p) hProd
  have hZero : (∏ i, (-X i₀ + X i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (neg_add_cancel (X i₀))
  rw [hZero] at hEval
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hEval.symm
  apply hdisj i₀ j
  have hSame : X i₀ = Y j := by omega
  dsimp only [X, Y] at hSame
  exact_mod_cast hSame



end DistinctMoments

open scoped BigOperators
open Finset

namespace LPS

private theorem shifted_power_sum {s : ℕ} (z : Fin s → ℕ) (B k : ℕ) :
    (∑ i, (B + z i) ^ k) =
      ∑ j ∈ range (k + 1), k.choose j * B ^ (k - j) * (∑ i, z i ^ j) := by
  calc
    (∑ i, (B + z i) ^ k) =
        ∑ i : Fin s, ∑ j ∈ range (k + 1), (k.choose j * B ^ (k - j)) * z i ^ j := by
      apply sum_congr rfl
      intro i _
      rw [add_comm B (z i), add_pow]
      apply sum_congr rfl
      intro j _
      simp only [Nat.cast_id]
      ac_rfl
    _ = ∑ j ∈ range (k + 1), k.choose j * B ^ (k - j) * (∑ i, z i ^ j) := by
      rw [sum_comm]
      simp only [mul_sum]

private theorem binomial_tail_lower {B k n m r : ℕ} {x : Fin n → ℕ} {y : Fin m → ℕ}
    (hr : r ≤ k)
    (hlt : (∑ i, x i ^ r) < (∑ i, y i ^ r))
    (hlo : ∀ j < r, (∑ i, x i ^ j) = (∑ i, y i ^ j))
    (heq : (∑ i, (B + x i) ^ k) = (∑ i, (B + y i) ^ k)) :
    B ^ (k - r) ≤ ∑ j ∈ Ico (r + 1) (k + 1), k.choose j * B ^ (k - j) * (∑ i, x i ^ j) := by
  let c (j : ℕ) := k.choose j * B ^ (k - j)
  let f (j : ℕ) := c j * (∑ i, x i ^ j)
  let g (j : ℕ) := c j * (∑ i, y i ^ j)
  change B ^ (k - r) ≤ ∑ j ∈ Ico (r + 1) (k + 1), f j
  have hs : (∑ j ∈ range (k + 1), f j) = ∑ j ∈ range (k + 1), g j := by
    simpa only [shifted_power_sum] using heq
  have hr' : r + 1 ≤ k + 1 := by omega
  rw [← sum_range_add_sum_Ico f hr', ← sum_range_add_sum_Ico g hr',
    sum_range_succ, sum_range_succ] at hs
  have hl : (∑ j ∈ range r, f j) = ∑ j ∈ range r, g j :=
    sum_congr rfl fun j hj => congrArg (c j * ·) (hlo j (mem_range.mp hj))
  rw [hl] at hs
  have hcoeff : B ^ (k - r) ≤ c r := by
    simpa [c, Nat.mul_comm] using Nat.le_mul_of_pos_left (B ^ (k - r)) (Nat.choose_pos hr)
  have hgap : B ^ (k - r) + f r ≤ g r := by
    calc
      B ^ (k - r) + f r ≤ c r + f r := Nat.add_le_add_right hcoeff _
      _ = c r * ((∑ i, x i ^ r) + 1) := by unfold f; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ g r := Nat.mul_le_mul_left _ hlt
  omega

private theorem binomial_tail_upper {B D k n r : ℕ} {x : Fin n → ℕ}
    (hDB : D ≤ B) (hx : ∀ i, x i ≤ D) :
    (∑ j ∈ Ico (r + 1) (k + 1), k.choose j * B ^ (k - j) * (∑ i, x i ^ j)) ≤
      n * 2 ^ k * D ^ (r + 1) * B ^ (k - (r + 1)) := by
  let C := n * D ^ (r + 1) * B ^ (k - (r + 1))
  calc
    _ ≤ ∑ j ∈ Ico (r + 1) (k + 1), k.choose j * C := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hjlo, hjhi⟩ := mem_Ico.mp hj
      have hm : (∑ i, x i ^ j) ≤ n * D ^ j := by
        calc
          (∑ i, x i ^ j) ≤ ∑ _i : Fin n, D ^ j :=
            sum_le_sum fun i _ => Nat.pow_le_pow_left (hx i) j
          _ = _ := by simp
      have hd : D ^ j ≤ D ^ (r + 1) * B ^ (j - (r + 1)) := by
        calc
          D ^ j = D ^ ((r + 1) + (j - (r + 1))) := by congr 1; omega
          _ = D ^ (r + 1) * D ^ (j - (r + 1)) := pow_add ..
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDB _)
      calc
        _ ≤ k.choose j * B ^ (k - j) * (n * D ^ j) := Nat.mul_le_mul_left _ hm
        _ ≤ k.choose j * B ^ (k - j) * (n * (D ^ (r + 1) * B ^ (j - (r + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
        _ = k.choose j * C := by
          calc
            _ = k.choose j * (n * D ^ (r + 1) * (B ^ (k - j) * B ^ (j - (r + 1)))) := by
              ac_rfl
            _ = _ := by rw [← pow_add, show k - j + (j - (r + 1)) = k - (r + 1) by omega]
    _ ≤ ∑ j ∈ range (k + 1), k.choose j * C :=
      sum_le_sum_of_subset fun _ hj => mem_range.mpr (mem_Ico.mp hj).2
    _ = _ := by rw [← sum_mul, Nat.sum_range_choose]; unfold C; ac_rfl

private theorem binomial_height_bound_of_lt {B D k n m r : ℕ}
    {x : Fin n → ℕ} {y : Fin m → ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D) (hr : r ≤ k)
    (hx : ∀ i, x i ≤ D) (hlt : (∑ i, x i ^ r) < (∑ i, y i ^ r))
    (hlo : ∀ j < r, (∑ i, x i ^ j) = (∑ i, y i ^ j))
    (heq : (∑ i, (B + x i) ^ k) = (∑ i, (B + y i) ^ k)) :
    r < k ∧ B ≤ (n + m) * 2 ^ k * D ^ (r + 1) := by
  have htail := binomial_tail_lower hr hlt hlo heq
  have hrk : r < k := by
    by_contra! h
    have hkr : r = k := Nat.le_antisymm hr h
    simp [hkr] at htail
  refine ⟨hrk, ?_⟩
  by_cases hDB : D ≤ B
  · have hc := htail.trans (binomial_tail_upper hDB hx)
    rw [show k - r = 1 + (k - (r + 1)) by omega, pow_add, pow_one] at hc
    exact (Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (by omega))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right n m)))
  · have hm : 0 < m := by
      cases m with
      | zero => simp at hlt
      | succ m => exact Nat.succ_pos m
    calc
      B ≤ D := by omega
      _ ≤ D ^ (r + 1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hD)
      _ ≤ (n + m) * 2 ^ k * D ^ (r + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))

/-- The first unequal offset moment is below the common power exponent, and bounds the shift. -/
theorem binomial_tail_obstruction {B D k n m r : ℕ} {x : Fin n → ℕ} {y : Fin m → ℕ}
    (hB : 1 ≤ B) (hD : 1 ≤ D) (hr : r ≤ k)
    (hx : ∀ i, x i ≤ D) (hy : ∀ i, y i ≤ D)
    (hne : (∑ i, x i ^ r) ≠ (∑ i, y i ^ r))
    (hlo : ∀ j < r, (∑ i, x i ^ j) = (∑ i, y i ^ j))
    (heq : (∑ i, (B + x i) ^ k) = (∑ i, (B + y i) ^ k)) :
    r < k ∧ B ≤ (n + m) * 2 ^ k * D ^ (r + 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact binomial_height_bound_of_lt hB hD hr hx hlt hlo heq
  · simpa only [Nat.add_comm m n] using
      binomial_height_bound_of_lt hB hD hr hy hgt (fun j hj => (hlo j hj).symm) heq.symm

/-- An equal-power identity with unequal offset moments has bounded shift. -/
theorem binomial_height_bound {B D k n m r : ℕ} {x : Fin n → ℕ} {y : Fin m → ℕ}
    (hB : 1 ≤ B) (hD : 1 ≤ D) (hr : r < k)
    (hx : ∀ i, x i ≤ D) (hy : ∀ i, y i ≤ D)
    (hne : (∑ i, x i ^ r) ≠ (∑ i, y i ^ r))
    (hlo : ∀ j < r, (∑ i, x i ^ j) = (∑ i, y i ^ j))
    (heq : (∑ i, (B + x i) ^ k) = (∑ i, (B + y i) ^ k)) :
    B ≤ (n + m) * 2 ^ k * D ^ (r + 1) :=
  (binomial_tail_obstruction hB hD hr.le hx hy hne hlo heq).2

end LPS

namespace LPSWidth

private theorem pow_increment (B D j : ℕ) :
    (B+D)^(j+1) ≤ B^(j+1) + (j+1)*D*(B+D)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx := Nat.mul_le_mul_left B ih
    calc
      (B+D)^(j+1+1) = B*(B+D)^(j+1)+D*(B+D)^(j+1) := by ring
      _ ≤ B*(B^(j+1)+(j+1)*D*(B+D)^j)+D*(B+D)^(j+1) := Nat.add_le_add_right hx _
      _ ≤ B^(j+1+1)+(j+1+1)*D*(B+D)^(j+1) := by
        have hm : B*((j+1)*D*(B+D)^j) ≤ (B+D)*((j+1)*D*(B+D)^j) := by gcongr; omega
        rw [Nat.mul_add]
        calc
          _ ≤ B*B^(j+1)+(B+D)*((j+1)*D*(B+D)^j)+D*(B+D)^(j+1) := by gcongr
          _ = _ := by ring

theorem unequal_width {B D k n m : ℕ} (hk : 0 < k) (hB : 0 < B) (hmn : m ≤ n)
    (x : Fin n → ℕ) (y : Fin m → ℕ) (hx : ∀ i, B ≤ x i) (hy : ∀ i, y i ≤ B+D)
    (he : ∑ i, x i ^ k = ∑ i, y i ^ k) :
    (n-m)*(B+D) ≤ n*k*D := by
  have hl : n*B^k ≤ ∑ i, x i^k := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.pow_le_pow_left (hx i) k))
  have hu : ∑ i, y i^k ≤ m*(B+D)^k := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.pow_le_pow_left (hy i) k))
  have hh := hl.trans (he ▸ hu)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp := Nat.mul_le_mul_left n (pow_increment B D j)
  rw [Nat.mul_add] at hp
  have hw := hp.trans (Nat.add_le_add_right hh _)
  have ha : (n-m)+m=n := Nat.sub_add_cancel hmn
  have hcancel : ((n-m)*(B+D))*(B+D)^j ≤ (n*(j+1)*D)*(B+D)^j := by
    have hsplit : n*(B+D)^(j+1) = (n-m)*(B+D)^(j+1)+m*(B+D)^(j+1) := by rw [← Nat.add_mul, ha]
    rw [hsplit, Nat.add_comm ((n-m)*_) _, Nat.add_le_add_iff_left] at hw
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hw
  exact Nat.le_of_mul_le_mul_right hcancel (by positivity)

end LPSWidth

namespace LPSWidth
open Polynomial

theorem root_dvd_lowest {P : ℤ[X]} {B : ℤ} (hB : B ≠ 0) (hr : P.IsRoot B) :
    B ∣ P.trailingCoeff := by
  obtain ⟨Q,rfl⟩ := (Polynomial.dvd_iff_isRoot).mpr hr
  rw [Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_eq_coeff_zero]
  · simp
  · simpa using hB

theorem translation_divisor {n m k B : ℕ} (x : Fin n → ℕ) (y : Fin m → ℕ)
    (hB : 0 < B) (he : ∑ i, (B+x i)^k = ∑ i, (B+y i)^k) :
    (B : ℤ) ∣ ((∑ i, (X + C (x i : ℤ))^k) - ∑ i, (X + C (y i : ℤ))^k).trailingCoeff := by
  apply root_dvd_lowest (by exact_mod_cast hB.ne')
  rw [IsRoot.def]
  simp only [eval_sub, eval_finsetSum, eval_pow, eval_add, eval_X, eval_C, sub_eq_zero]
  exact_mod_cast he

end LPSWidth

open Polynomial

/-- Unequal lengths: only bases within this explicit linear bound in the diameter need testing. -/
def H1 : Prop := ∀ k n m D : ℕ, 5 ≤ k → 0 < m → m < n → n+m < k → 0 < D →
  ∀ (x : Fin n → ℕ) (y : Fin m → ℕ), (∀ i, x i ≤ D) → (∀ j, y j ≤ D) →
  (∀ i j, x i ≠ y j) → ((∃ i, x i = 0) ∨ (∃ j, y j = 0)) →
  ((∃ i, x i = D) ∨ (∃ j, y j = D)) →
  ∀ B : ℕ, 0 < B → (n-m)*(B+D) ≤ n*k*D →
    (B : ℤ) ∣ ((∑ i, (X+C (x i : ℤ))^k) - ∑ j, (X+C (y j : ℤ))^k).trailingCoeff →
    (∑ i, (B+x i)^k) ≠ ∑ j, (B+y j)^k

/-- Equal lengths: Newton's identities bound the first differing moment by the common length. -/
def H2 : Prop := ∀ k n D : ℕ, 5 ≤ k → 0 < n → n+n < k → 0 < D →
  ∀ (x y : Fin n → ℕ), (∀ i, x i ≤ D) → (∀ j, y j ≤ D) →
  (∀ i j, x i ≠ y j) → ((∃ i, x i = 0) ∨ (∃ j, y j = 0)) →
  ((∃ i, x i = D) ∨ (∃ j, y j = D)) →
  ∀ B : ℕ, 0 < B → B ≤ (n+n)*2^k*D^(n+1) →
    (B : ℤ) ∣ ((∑ i, (X+C (x i : ℤ))^k) - ∑ j, (X+C (y j : ℤ))^k).trailingCoeff →
    (∑ i, (B+x i)^k) ≠ ∑ j, (B+y j)^k

theorem sorted_cases (h1 : H1) (h2 : H2) {k n m : ℕ} (hk : 5 ≤ k) (hm : 0 < m)
    (hmn : m ≤ n) (hs : n+m < k) (x : Fin n → ℕ) (y : Fin m → ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hd : ∀ i j, x i ≠ y j)
    (he : ∑ i, x i ^ k = ∑ j, y j ^ k) : False := by
  classical
  let S := Finset.univ.image x ∪ Finset.univ.image y
  have memS (a : ℕ) : a ∈ S ↔ (∃ i, x i = a) ∨ (∃ j, y j = a) := by simp [S]
  have hy0 : Fin m := ⟨0,hm⟩
  have hx0 : Fin n := ⟨0,hm.trans_le hmn⟩
  have hS : S.Nonempty := ⟨_,(memS _).2 (.inr ⟨hy0,rfl⟩)⟩
  let B := S.min' hS
  let U := S.max' hS
  let D := U-B
  have bounds {a : ℕ} (ha : a ∈ S) : B ≤ a ∧ a ≤ U := ⟨S.min'_le _ ha,S.le_max' _ ha⟩
  have hmin := (memS B).mp (S.min'_mem hS)
  have hmax := (memS U).mp (S.max'_mem hS)
  have hB : 0 < B := by rcases hmin with ⟨i,hi⟩|⟨j,hj⟩; exact hi ▸ hx i; exact hj ▸ hy j
  have xb (i) := bounds ((memS _).2 (.inl ⟨i,rfl⟩))
  have yb (j) := bounds ((memS _).2 (.inr ⟨j,rfl⟩))
  have hD : 0 < D := by have := xb hx0; have := yb hy0; have := hd hx0 hy0; dsimp [D]; omega
  let u := fun i => x i-B
  let v := fun j => y j-B
  have xu (i) : B+u i=x i := by have := xb i; dsimp [u]; omega
  have yv (j) : B+v j=y j := by have := yb j; dsimp [v]; omega
  have ub (i) : u i ≤ D := Nat.sub_le_sub_right (xb i).2 _
  have vb (j) : v j ≤ D := Nat.sub_le_sub_right (yb j).2 _
  have hd' (i j) : u i ≠ v j := by have := xu i; have := yv j; have := hd i j; omega
  have low : (∃ i, u i=0) ∨ (∃ j, v j=0) := by
    rcases hmin with ⟨i,hi⟩|⟨j,hj⟩
    · exact .inl ⟨i,by simp [u,hi]⟩
    · exact .inr ⟨j,by simp [v,hj]⟩
  have top : (∃ i, u i=D) ∨ (∃ j, v j=D) := by
    rcases hmax with ⟨i,hi⟩|⟨j,hj⟩
    · exact .inl ⟨i,by simp [u,D,hi]⟩
    · exact .inr ⟨j,by simp [v,D,hj]⟩
  have eq' : ∑ i, (B+u i)^k = ∑ j, (B+v j)^k := by simpa only [xu,yv] using he
  have hdiv := LPSWidth.translation_divisor u v hB eq'
  rcases hmn.eq_or_lt with h|h
  · subst m
    let P := fun r : ℕ => (∑ i, u i^r) ≠ ∑ j, v j^r
    obtain ⟨a,ha,hh⟩ := DistinctMoments.exists_ne_moment_of_eq_length hm u v hd'
    have ex : ∃ r, P r := ⟨a,hh⟩
    have hle := (Nat.find_min' ex hh).trans ha
    have hh' := LPS.binomial_height_bound hB hD (show Nat.find ex < k by omega) ub vb
      (Nat.find_spec ex) (fun j hj => not_ne_iff.mp (Nat.find_min ex hj)) eq'
    apply h2 k n D hk hm hs hD u v ub vb hd' low top B hB _ hdiv eq'
    exact hh'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (by omega)))
  · apply h1 k n m D hk hm h hs hD u v ub vb hd' low top B hB _ hdiv eq'
    apply LPSWidth.unequal_width (by omega) hB h.le x y (fun i => (xb i).1) _ he
    intro j
    rw [← yv j]
    exact Nat.add_le_add_left (vb j) B

theorem main : H1 → H2 → OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1.H2 := by
  intro h1 h2 k n m x y hk hn hm hx hy hd he
  by_contra! hs
  rcases le_total m n with h|h
  · exact sorted_cases h1 h2 hk hm h hs x y hx hy hd he
  · exact sorted_cases h1 h2 hk hn h (by omega) y x hy hx (fun i j => (hd j i).symm) he.symm

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R2
