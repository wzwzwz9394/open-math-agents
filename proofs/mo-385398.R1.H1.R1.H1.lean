import OMAReductions.R_mo_385398_R1_H1_R1

-- Credit: @thematthewdunlop-cpu

-- uses note #2657230
-- uses note #2657244
-- uses note #2657869

/-!
Adapted from @Ho2ru's permanent certificate for MO 385398 and
the symmetrization argument in the cited LTS desk notes.
The new weighted complex pairing and character orthogonality
give an exact identity for a coefficient of the original determinant.
-/

namespace Mo385398Path
open MvPolynomial Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def ones (ι : Type) [Fintype ι] : ι →₀ ℕ := ∑ i, Finsupp.single i 1
def lin (a : ι → ℚ) : MvPolynomial ι ℚ := ∑ i, C (a i) * X i

lemma coeff_perm (M : Matrix ι ι ℚ) :
    coeff (ones ι) (∏ i, lin (fun j => M j i)) = M.permanent := by
  unfold lin Matrix.permanent
  rw [Fintype.prod_sum, coeff_sum]
  symm
  have inj : Function.Injective (fun e : Equiv.Perm ι => (e : ι → ι)) :=
    fun _ _ h => Equiv.ext (congrFun h)
  refine Fintype.sum_of_injective _ inj _ _ ?_ ?_
  · intro f hf
    have ne : (∑ i, Finsupp.single (f i) (1 : ℕ)) ≠ ones ι := by
      intro h
      have s : Function.Surjective f := by
        intro j
        by_contra hj
        have z := DFunLike.congr_fun h j
        simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply,
          show ∀ i, f i ≠ j from not_exists.mp hj] at z
      exact hf ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
        ⟨s,rfl⟩), rfl⟩
    have m : (∏ i, X (f i) : MvPolynomial ι ℚ) =
        monomial (∑ i, Finsupp.single (f i) 1) 1 :=
      (monomial_sum_one univ (fun i => Finsupp.single (f i) 1)).symm
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul, m, coeff_monomial, if_neg ne, mul_zero]
  · intro e
    have m : (∏ i, X i : MvPolynomial ι ℚ) = monomial (ones ι) 1 :=
      (monomial_sum_one univ (fun i => Finsupp.single i 1)).symm
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul, Equiv.prod_comp e (X (R := ℚ)),
        m, coeff_monomial, if_pos rfl, mul_one]

end
end Mo385398Path

namespace Mo385398Path
open MvPolynomial Finset OMA.S_mo_385398
noncomputable section
variable {n : ℕ}
abbrev E (n : ℕ) := Σ i : Fin n, {j : Fin n // i < j}
abbrev P (n : ℕ) := MvPolynomial (E n) ℚ
abbrev S (n : ℕ) := Equiv.Perm (Fin n)

def δ (i j : Fin n) : ℚ := if i = j then 1 else 0
def β (i k : Fin n) : ℚ :=
  δ i k - if h : i.val = 0 then 0 else δ ⟨i-1,by omega⟩ k
def T (e : E n) (k : Fin n) : ℚ := β e.2.val k - β e.1 k
def M (σ : S n) : Matrix (E n) (E n) ℚ :=
  Matrix.of fun f e => T e (σ.symm f.2.val) - T e (σ.symm f.1)

lemma lin_sub {ι : Type} [Fintype ι] (a b : ι → ℚ) :
    lin (fun i => a i - b i) = lin a - lin b := by
  simp only [lin, map_sub, sub_mul, sum_sub_distrib]

lemma edgeProd (x : Fin n → P n) :
    (∏ e : E n, (x e.2.val - x e.1)) = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde, Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  exact (prod_subtype (p := fun j => i < j) (Ioi i) (fun _ => mem_Ioi)
    (fun j => x j - x i)).symm
def W (k : Fin n) : P n := lin fun e => T e k

lemma dual (σ : S n) :
    (M σ).permanent =
       coeff (ones (E n)) ((Matrix.vandermonde (fun i => W (σ.symm i))).det) := by
  rw [← Matrix.permanent_transpose, ← coeff_perm, ← edgeProd]
  simp only [Matrix.transpose_apply, M, Matrix.of_apply, lin_sub, W]

lemma orient (σ : S n) :
    (M σ).permanent = (σ.sign : ℤ) * (M (1 : S n)).permanent := by
  rw [dual, dual, Matrix.det_vandermonde, Matrix.det_vandermonde]
  have h := Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod (R := P n)
    (f := fun i j => W j - W i) (σ⁻¹) (by intro i j; abel)
  rw [Equiv.Perm.sign_inv] at h
  change coeff _ (∏ i, ∏ j ∈ Ioi i, (W (σ⁻¹ j) - W (σ⁻¹ i))) = _
  rw [h, ← map_intCast (C (σ := E n) (R := ℚ)), coeff_C_mul]
  rfl
end
end Mo385398Path

namespace Mo385398Path
open MvPolynomial Finset OMA.S_mo_385398
noncomputable section
variable {n : ℕ}

def incidence (i : Fin n) : P n := lin fun f => δ i f.2.val - δ i f.1

lemma entry (σ : S n) (i : Fin n) :
    bind₁ incidence (diffs n σ i) =
      lin (fun f => β i (σ.symm f.2.val) - β i (σ.symm f.1)) := by
  have hd (a b : Fin n) : δ a (σ.symm b) = δ (σ a) b := by
    unfold δ
    simp only [show a = σ.symm b ↔ σ a = b from σ.eq_symm_apply]
  by_cases h : i.val = 0
  · simp only [OMA.S_mo_385398.diffs, h, ↓reduceDIte, sub_zero, bind₁_X_right, incidence, β, hd]
  · simp only [OMA.S_mo_385398.diffs, h, ↓reduceDIte, map_sub, bind₁_X_right, incidence, β, hd, lin_sub]
    abel

lemma permOne (σ : S n) :
    coeff (ones (E n)) (bind₁ incidence (Matrix.vandermonde (diffs n σ)).det) =
      (M σ).permanent := by
  rw [AlgHom.map_det, ← coeff_perm]
  have mat : (Matrix.vandermonde (diffs n σ)).map (bind₁ incidence) =
      Matrix.vandermonde (fun i => bind₁ incidence (diffs n σ i)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.vandermonde_apply, map_pow]
  change coeff _ ((Matrix.vandermonde (diffs n σ)).map (bind₁ incidence)).det = _
  rw [mat, ← edgeProd]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  simp only [entry, M, Matrix.of_apply, T, lin_sub]
  abel

theorem certificate (n : ℕ) :
    coeff (ones (E n)) (bind₁ incidence (D n)) =
    (Fintype.card (S n) : ℚ) * (M (1 : S n)).permanent := by
  rw [D, map_sum, coeff_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_intCast, ← map_intCast (C (σ := E n) (R := ℚ)), coeff_C_mul,
    permOne, orient σ, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem original_of_permanent (n : ℕ) (h : (M (1 : S n)).permanent ≠ 0) : D n ≠ 0 := by
  intro hz
  have hb := certificate n
  rw [hz, map_zero, coeff_zero] at hb
  exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) h hb.symm

end
end Mo385398Path

namespace Mo385398Path
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

-- Weighted complex form of @Ho2ru's pairing trick in the MO 385398 desk notes.
def sym (R : ι → κ → ℂ) (f : ι → κ) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∏ i, R (σ i) (f i)

def kernel (R : ι → κ → ℂ) (u : κ → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ r, R i r * conj (R j r) * u r

lemma pair (R : ι → κ → ℂ) (u : κ → ℂ) (τ : Equiv.Perm ι) :
    (∑ f : ι → κ, sym R f * (∏ i, conj (R (τ i) (f i))) * ∏ i, u (f i)) =
      (kernel R u).permanent := by
  simp only [sym, sum_mul, ← prod_mul_distrib]
  rw [sum_comm, ← Matrix.permanent_permute_rows τ]
  unfold Matrix.permanent
  refine sum_congr rfl fun σ _ => ?_
  simp only [kernel, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  rw [Fintype.prod_sum]

lemma weighted (R : ι → κ → ℂ) (u : κ → ℂ) :
    (∑ f, sym R f * conj (sym R f) * ∏ i, u (f i)) =
      (Fintype.card (Equiv.Perm ι) : ℂ) * (kernel R u).permanent := by
  have aux (f : ι → κ) : conj (sym R f) =
      ∑ τ : Equiv.Perm ι, ∏ i, conj (R (τ i) (f i)) := by
    simp only [sym, map_sum, map_prod]
  simp_rw [aux, mul_sum, sum_mul]
  rw [sum_comm]
  simp only [pair, sum_const, card_univ, nsmul_eq_mul]

end
end Mo385398Path

namespace Mo385398Path
open Finset
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ζ : ℂ}

lemma unit_power (hζ : IsPrimitiveRoot ζ (n+1)) (j : ℕ) :
    ζ^j * conj (ζ^j) = 1 := by
  rw [Complex.mul_conj', norm_pow, hζ.norm'_eq_one (Nat.succ_ne_zero n)]
  simp

lemma char_sum (hζ : IsPrimitiveRoot ζ (n+1)) (i j : ℕ)
    (hi : i < n+1) (hj : j < n+1) :
    (∑ r : Fin (n+1), (ζ^i)^r.val * conj ((ζ^j)^r.val)) =
    if i = j then ((n+1 : ℕ) : ℂ) else 0 := by
  simp_rw [map_pow _ (ζ^j), ← mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ζ^i * conj (ζ^j))^k)]
  split
  · subst i
    rw [unit_power hζ]
    simp
  · rename_i h
    have ne : ζ^i * conj (ζ^j) ≠ 1 := by
      intro bad
      apply h
      apply hζ.pow_inj hi hj
      rw [← mul_one (ζ^i), ← unit_power hζ j]
      calc
        _ = ζ^j * (ζ^i * conj (ζ^j)) := by ring
        _ = _ := by rw [bad, mul_one]
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr ne)
    rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm i, Nat.mul_comm j, pow_mul, pow_mul, hζ.pow_eq_one]
    simp

end
end Mo385398Path

namespace Mo385398Path
open Finset
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ζ : ℂ}

def row (ζ : ℂ) (i : Fin n) (r : Fin (n+1)) : ℂ :=
  (ζ^i.val)^r.val

def edge (ζ : ℂ) (e : E n) (r : Fin (n+1)) : ℂ :=
  row ζ e.2.val r - row ζ e.1 r

def diffWeight (ζ : ℂ) (r : Fin (n+1)) : ℂ := 1 - ζ^r.val

lemma shift_row (hζ : IsPrimitiveRoot ζ (n+1)) (i j : Fin n) :
    ∑ r : Fin (n+1), row ζ i r * conj (row ζ j r) * diffWeight ζ r =
      ((n+1 : ℕ) : ℂ) * (β j i : ℂ) := by
  have f (r : Fin (n+1)) :
      row ζ i r * conj (row ζ j r) * diffWeight ζ r =
      (ζ^i.val)^r.val * conj ((ζ^j.val)^r.val) -
      (ζ^(i.val+1))^r.val * conj ((ζ^j.val)^r.val) := by
    rw [row, row, diffWeight, pow_succ, mul_pow]
    ring
  simp_rw [f]
  rw [sum_sub_distrib, char_sum hζ _ _ (by omega) (by omega),
    char_sum hζ _ _ (by omega) (by omega)]
  unfold β δ
  by_cases hj : j.val = 0
  ·
    simp [hj, Fin.ext_iff, eq_comm]
    split <;> simp
  · have hb : (j.val - 1 = i.val) ↔ (i.val + 1 = j.val) := by omega
    simp only [hj, ↓reduceDIte, Fin.ext_iff, hb, eq_comm (a := j.val) (b := i.val)]
    split_ifs <;> simp

lemma shift_edge (hζ : IsPrimitiveRoot ζ (n+1)) (i : Fin n) (e : E n) :
    (∑ r : Fin (n+1), row ζ i r * conj (edge ζ e r) * diffWeight ζ r) =
      ((n+1 : ℕ) : ℂ) * (T e i : ℂ) := by
  unfold edge
  simp only [map_sub, mul_sub, sub_mul, sum_sub_distrib, shift_row hζ, T, Rat.cast_sub]

lemma kernel_path (hζ : IsPrimitiveRoot ζ (n+1)) :
    kernel (edge (n := n) ζ) (diffWeight ζ) =
      ((n+1 : ℕ) : ℂ) • (M (1 : S n)).map (Rat.castHom ℂ) := by
  ext f e : 1
  change (∑ r : Fin (n+1), (row ζ f.2.val r - row ζ f.1 r) *
    conj (edge ζ e r) * diffWeight ζ r) = _
  simp only [sub_mul, sum_sub_distrib, shift_edge hζ, Matrix.smul_apply, smul_eq_mul,
    M, Matrix.map_apply, Matrix.of_apply, show (1 : S n).symm = 1 from rfl, Equiv.Perm.one_apply,
    Rat.cast_sub, Rat.coe_castHom, mul_sub]

end
end Mo385398Path

namespace Mo385398Path
open Finset MvPolynomial OMA.S_mo_385398
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ζ : ℂ}

lemma perm_cast (B : Matrix (E n) (E n) ℚ) :
    (B.map (Rat.castHom ℂ)).permanent = (B.permanent : ℂ) := by
  simp only [Matrix.permanent, Matrix.map_apply, Rat.coe_castHom,
    Rat.cast_sum, Rat.cast_prod]

theorem spectral (hζ : IsPrimitiveRoot ζ (n+1)) :
    (∑ f : E n → Fin (n+1), sym (edge ζ) f * conj (sym (edge ζ) f) *
      ∏ e, diffWeight ζ (f e)) * (Fintype.card (S n) : ℂ) =
    (Fintype.card (Equiv.Perm (E n)) : ℂ) *
      ((n+1 : ℕ) : ℂ) ^ Fintype.card (E n) *
      ((coeff (ones (E n)) (bind₁ incidence (D n)) : ℚ) : ℂ) := by
  rw [weighted, kernel_path hζ, Matrix.permanent_smul, perm_cast, certificate,
    Rat.cast_mul, Rat.cast_natCast]
  ring

end
end Mo385398Path

theorem OMA.solution : OMA.R_mo_385398_R1_H1_R1.H1 := by
  intro n ζ hζ hz
  have h := Mo385398Path.spectral hζ
  rw [hz, map_zero, MvPolynomial.coeff_zero, Rat.cast_zero, mul_zero] at h
  have t := congrArg Complex.re ((mul_eq_zero.mp h).resolve_right
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Mo385398Path.S n) : ℂ) ≠ 0))
  simp only [Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.zero_re] at t
  exact t
