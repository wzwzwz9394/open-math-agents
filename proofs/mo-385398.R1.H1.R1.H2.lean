import OMAReductions.R_mo_385398_R1_H1_R1

-- Credit: @thematthewdunlop-cpu

-- uses note #2657230
-- uses note #2657869

/-!
The squarefree coefficient and symmetrization arguments adapt @Ho2ru's
MO 385398 desk notes. The cyclic minor relation kills the zero residue.
The Fourier transform of the other masses depends on whether a shift
fixes the omitted vertex. Its values agree away from the identity
because permutations fixing that vertex act transitively on the rest.
Fourier inversion gives equal masses.
-/

namespace Mo385398Frequency
open Finset
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ζ : ℂ}

abbrev E (n : ℕ) := Σ i : Fin n, {j : Fin n // i < j}

def row (ζ : ℂ) (i : Fin n) (r : Fin (n+1)) : ℂ :=
  (ζ^i.val)^r.val

def edge (ζ : ℂ) (e : E n) (r : Fin (n+1)) : ℂ :=
  row ζ e.2.val r - row ζ e.1 r

end
end Mo385398Frequency

namespace Mo385398Frequency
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
end Mo385398Frequency

namespace Mo385398Frequency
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
end Mo385398Frequency

namespace Mo385398Minor
open Finset Matrix Equiv
variable {n : ℕ}

lemma sign_shift (hn : Even n) (a : Fin (n+1)) :
    Perm.sign (Equiv.addRight a) = 1 := by
  have hz : ∀ b : Fin (n+1), Perm.sign (Equiv.addRight b) = 1 →
      Perm.sign (Equiv.addRight (b+1)) = 1 := by
    intro b hb
    have heq : Equiv.addRight (b+1) = finRotate (n+1) * Equiv.addRight b := by
      ext i
      simp only [Perm.mul_apply, Equiv.coe_addRight, finRotate_apply, add_assoc]
    rw [heq, map_mul, hb, mul_one, sign_finRotate, Nat.add_sub_cancel, hn.neg_one_pow]
  induction a using Fin.induction with
  | zero =>
    have h0 : Equiv.addRight (0 : Fin (n+1)) = 1 := by ext x; simp
    rw [h0, map_one]
  | succ i ih =>
    have e : i.succ = i.castSucc + 1 := by
      rw [← finRotate_apply]
      exact (finRotate_of_lt i.isLt).symm
    rw [e]
    exact hz _ ih

variable {R : Type} [CommRing R]
def augmented (x w : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i => Fin.cons (w i) (fun j : Fin n => (x i)^j.val)

lemma first (x : Fin (n+1) → R) :
    (augmented x (fun i => if i = 0 then 1 else 0)).det =
      (Matrix.vandermonde (fun j : Fin n => x j.succ)).det := by
  rw [Matrix.det_succ_column_zero]
  simp only [augmented, Matrix.of_apply, Fin.cons_zero, mul_ite, ite_mul, mul_zero,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

lemma removed (hn : Even n) (x : Fin (n+1) → R) (a : Fin (n+1)) :
    (augmented x (fun i => if i = a then 1 else 0)).det =
      (Matrix.vandermonde (fun j : Fin n => x (j.succ + a))).det := by
  have hi := det_permute (Equiv.addRight a) (augmented x (fun i => if i = a then 1 else 0))
  rw [sign_shift hn, Units.val_one, Int.cast_one, one_mul] at hi
  rw [← hi, ← first (fun i => x (i + a))]
  congr 1
  ext i j
  simp [augmented]

lemma cancel (hn : Even n) (hp : 0 < n) (x : Fin (n+1) → R) :
    (∑ a : Fin (n+1), (Matrix.vandermonde (fun j : Fin n => x (j.succ + a))).det) = 0 := by
  have z : (augmented x (fun _ => 1)).det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := 0) (j := (⟨0,hp⟩ : Fin n).succ)
      (Fin.succ_ne_zero _).symm fun k => ?_
    simp only [augmented, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, pow_zero]
  simp_rw [← removed hn x]
  conv_rhs => rw [← z, Matrix.det_succ_column_zero]
  conv_lhs => arg 2; ext a; rw [Matrix.det_succ_column_zero]
  simp only [augmented, Matrix.of_apply, Fin.cons_zero, mul_ite, ite_mul, mul_zero,
    zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, mul_one]
  refine sum_congr rfl fun a _ => ?_
  congr 2

end Mo385398Minor

namespace Mo385398Minor
open MvPolynomial Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def ones (ι : Type) [Fintype ι] : ι →₀ ℕ := ∑ i, Finsupp.single i 1
def lin (a : ι → ℂ) : MvPolynomial ι ℂ := ∑ i, C (a i) * X i

lemma coeff_perm (M : Matrix ι ι ℂ) :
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
    have m : (∏ i, X (f i) : MvPolynomial ι ℂ) =
        monomial (∑ i, Finsupp.single (f i) 1) 1 :=
      (monomial_sum_one univ (fun i => Finsupp.single (f i) 1)).symm
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul, m, coeff_monomial, if_neg ne, mul_zero]
  · intro e
    have m : (∏ i, X i : MvPolynomial ι ℂ) = monomial (ones ι) 1 :=
      (monomial_sum_one univ (fun i => Finsupp.single i 1)).symm
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul, Equiv.prod_comp e (X (R := ℂ)),
        m, coeff_monomial, if_pos rfl, mul_one]

end
end Mo385398Minor

namespace Mo385398Minor
open MvPolynomial Finset OMA.S_mo_385398
noncomputable section
variable {n : ℕ}
abbrev E (n : ℕ) := Σ i : Fin n, {j : Fin n // i < j}
abbrev P (n : ℕ) := MvPolynomial (E n) ℂ
lemma lin_sub {ι : Type} [Fintype ι] (a b : ι → ℂ) :
    lin (fun i => a i - b i) = lin a - lin b := by
  simp only [lin, map_sub, sub_mul, sum_sub_distrib]

lemma edgeProd (x : Fin n → P n) :
    (∏ e : E n, (x e.2.val - x e.1)) = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde, Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  exact (prod_subtype (p := fun j => i < j) (Ioi i) (fun _ => mem_Ioi)
    (fun j => x j - x i)).symm
end
end Mo385398Minor

namespace Mo385398Minor
open Finset MvPolynomial
noncomputable section
variable {n : ℕ} {ζ : ℂ}

def samples (ζ : ℂ) (f : E n → Fin (n+1)) (a : Fin (n+1)) : P n :=
  lin (fun e => (ζ^a.val)^(f e).val)

lemma shifted (hζ : IsPrimitiveRoot ζ (n+1)) (f : E n → Fin (n+1)) (a : Fin (n+1))
    (j : Fin n) :
    samples ζ f (j.succ + a) = lin fun e => Mo385398Frequency.row ζ j (f e) *
      (ζ^(f e).val)^(a.val+1) := by
  unfold samples
  congr 1
  funext e
  have wrap (k : ℕ) : ζ^(k % (n+1)) = ζ^k := by
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  rw [Fin.val_add, wrap, Fin.val_succ, Mo385398Frequency.row,
    show j.val + 1 + a.val = j.val + (a.val+1) by omega, pow_add, mul_pow,
    ← pow_mul ζ (a.val + 1), Nat.mul_comm (a.val + 1), pow_mul]

lemma rotated_coeff (hζ : IsPrimitiveRoot ζ (n+1)) (f : E n → Fin (n+1)) (a : Fin (n+1)) :
    coeff (ones (E n)) (Matrix.vandermonde (fun j : Fin n =>
      samples ζ f (j.succ + a))).det =
      Mo385398Frequency.sym (Mo385398Frequency.edge ζ) f * (ζ ^ (∑ e, (f e).val))^(a.val+1) := by
  rw [← edgeProd]
  simp_rw [shifted hζ, ← lin_sub, ← sub_mul]
  let B : Matrix (E n) (E n) ℂ := Matrix.of fun i j =>
    Mo385398Frequency.edge ζ i (f j) * (ζ^(f j).val)^(a.val+1)
  change coeff (ones (E n)) (∏ i, lin (fun j => B.transpose j i)) = _
  rw [coeff_perm, Matrix.permanent_transpose]
  simp only [Matrix.permanent, B, Matrix.of_apply, prod_mul_distrib,
    prod_pow, prod_pow_eq_pow_sum, Mo385398Frequency.sym, sum_mul]

theorem vanish (hn : Even n) (hp : 0 < n) (hζ : IsPrimitiveRoot ζ (n+1))
    (f : E n → Fin (n+1)) (hw : (n+1) ∣ ∑ e, (f e).val) :
    Mo385398Frequency.sym (Mo385398Frequency.edge ζ) f = 0 := by
  have h := congrArg (coeff (ones (E n))) (cancel hn hp (samples ζ f))
  rw [coeff_sum, coeff_zero] at h
  simp_rw [rotated_coeff hζ, (hζ.pow_eq_one_iff_dvd _).mpr hw, one_pow, mul_one] at h
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

end
end Mo385398Minor

namespace Mo385398Minor
open Finset MvPolynomial Equiv
noncomputable section
variable {n : ℕ}

abbrev G (n : ℕ) := Perm (Fin (n+1))

def hit (j k : Fin (n+1)) : ℂ := if j = k then 1 else 0

def z (j : Fin (n+1)) (f : E n) : ℂ :=
  hit j f.2.val.succ - hit j f.1.succ

def overlap (σ : G n) : Matrix (E n) (E n) ℂ :=
  Matrix.of fun f e => z (σ e.2.val.succ) f - z (σ e.1.succ) f

def signed (σ : G n) : ℂ :=
  ((σ.sign : ℤ) : ℂ) * (overlap σ).permanent

lemma overlap_det (σ : G n) :
    (overlap σ).permanent = coeff (ones (E n))
      (Matrix.vandermonde (fun i : Fin n => lin (z (σ i.succ)))).det := by
  rw [← coeff_perm, ← edgeProd]
  simp only [overlap, Matrix.of_apply, lin_sub]

lemma signed_right (σ τ : G n) (h : τ 0 = 0) : signed (σ * τ) = signed σ := by
  obtain ⟨⟨p,e⟩,rfl⟩ := (Perm.decomposeFin (n := n)).symm.surjective τ
  simp only [Perm.decomposeFin_symm_apply_zero] at h
  subst p
  have sign_eq : Perm.sign (Perm.decomposeFin.symm (0,e)) = Perm.sign e := by
    rw [Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
  let A := Matrix.vandermonde (fun i : Fin n => lin (z (σ i.succ)))
  have dm : Matrix.vandermonde (fun i : Fin n =>
      lin (z ((σ * Perm.decomposeFin.symm (0,e)) i.succ))) =
      A.submatrix e id := by
    ext i j
    simp [A, Matrix.vandermonde_apply]
  rw [signed, signed, overlap_det, overlap_det, dm, Matrix.det_permute,
    ← map_intCast (C (σ := E n) (R := ℂ)), coeff_C_mul, map_mul, sign_eq, Units.val_mul,
    Int.cast_mul, ← mul_assoc, mul_assoc _ ((e.sign : ℤ) : ℂ) ((e.sign : ℤ) : ℂ),
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp [A]

lemma signed_inv (σ : G n) : signed σ⁻¹ = signed σ := by
  have h (i j : Fin (n+1)) : hit (σ⁻¹ i) j = hit (σ j) i := by
    simp only [hit, Perm.inv_def, σ.symm_apply_eq, eq_comm (a := i) (b := σ j)]
  have tr : overlap σ⁻¹ = (overlap σ).transpose := by
    ext f e : 1
    simp only [overlap, Matrix.transpose_apply, Matrix.of_apply, z, h]
    ring
  rw [signed, signed, tr, Matrix.permanent_transpose, Perm.sign_inv]

lemma signed_left (σ τ : G n) (h : τ 0 = 0) : signed (τ * σ) = signed σ := by
  rw [← signed_inv (τ * σ), mul_inv_rev, signed_right, signed_inv]
  exact (Equiv.symm_apply_eq τ).mpr h.symm

lemma same_nonzero (σ τ : G n) (hs : σ 0 ≠ 0) (ht : τ 0 ≠ 0) :
    signed σ = signed τ := by
  let b := swap (σ 0) (τ 0)
  have hb : b 0 = 0 := swap_apply_of_ne_of_ne hs.symm ht.symm
  have fix : (σ⁻¹ * b * τ) 0 = 0 := by
    simp [b]
  rw [← signed_right σ (σ⁻¹ * b * τ) fix, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
    one_mul, signed_left τ b hb]

end
end Mo385398Minor

namespace Mo385398Minor
open Finset Equiv Mo385398Frequency
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ζ : ℂ}

lemma plane (hζ : IsPrimitiveRoot ζ (n+1)) (i j : Fin n) (a : Fin (n+1)) :
    (∑ r : Fin (n+1), Mo385398Frequency.row ζ i r * conj (Mo385398Frequency.row ζ j r) * (ζ^a.val)^r.val) =
    ((n+1 : ℕ) : ℂ) * hit (i.succ + a) j.succ := by
  have wrap (k : ℕ) : ζ^(k % (n+1)) = ζ^k := by rw [hζ.eq_orderOf, pow_mod_orderOf]
  have aux (r : Fin (n+1)) :
      Mo385398Frequency.row ζ i r * conj (Mo385398Frequency.row ζ j r) * (ζ^a.val)^r.val =
        (ζ^(i.castSucc+a).val)^r.val * conj ((ζ^j.val)^r.val) := by
    rw [Fin.val_add, wrap, Fin.val_castSucc, pow_add, mul_pow, Mo385398Frequency.row, Mo385398Frequency.row]
    ring
  have succ (b : Fin n) : b.succ = b.castSucc + 1 := by
    rw [← finRotate_apply]; exact (finRotate_of_lt b.isLt).symm
  simp_rw [aux]
  rw [char_sum hζ _ _ (i.castSucc+a).isLt (Nat.lt_succ_of_lt j.isLt), hit, succ i, succ j, add_right_comm]
  simp only [add_left_inj, Fin.ext_iff, Fin.val_castSucc]
  split <;> simp

lemma overlap_shift (hζ : IsPrimitiveRoot ζ (n+1)) (a : Fin (n+1)) :
    kernel (edge (n := n) ζ) (fun r => (ζ^a.val)^r.val) =
    ((n+1 : ℕ) : ℂ) • (overlap (Equiv.addRight a)).transpose := by
  ext f e : 1
  simp only [kernel, Matrix.of_apply, edge, map_sub, sub_mul, mul_sub, sum_sub_distrib,
    plane hζ, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, overlap, z, Equiv.coe_addRight]
  ring

def residue (f : E n → Fin (n+1)) : Fin (n+1) :=
  ⟨(∑ e, (f e).val) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

def W (ζ : ℂ) (f : E n → Fin (n+1)) : ℂ :=
  Mo385398Frequency.sym (edge ζ) f * conj (Mo385398Frequency.sym (edge ζ) f)

def transform (ζ : ℂ) (a : Fin (n+1)) : ℂ :=
  ∑ f : E n → Fin (n+1), W ζ f * (ζ^(residue f).val)^a.val

lemma value (hn : Even n) (hζ : IsPrimitiveRoot ζ (n+1)) (a : Fin (n+1)) :
    transform ζ a = (Fintype.card (Perm (E n)) : ℂ) *
      (((n+1 : ℕ) : ℂ)^Fintype.card (E n) * signed (Equiv.addRight a)) := by
  have wrap (k : ℕ) : ζ^(k % (n+1)) = ζ^k := by rw [hζ.eq_orderOf, pow_mod_orderOf]
  have aux (f : E n → Fin (n+1)) : (ζ^(residue f).val)^a.val = ∏ i, (ζ^a.val)^(f i).val := by
    unfold residue
    rw [wrap, prod_pow_eq_pow_sum, ← pow_mul, Nat.mul_comm, pow_mul]
  unfold transform W
  simp_rw [aux]
  rw [weighted (edge (n := n) ζ) (fun r : Fin (n+1) => (ζ^a.val)^r.val), overlap_shift hζ, Matrix.permanent_smul, Matrix.permanent_transpose,
    signed, sign_shift hn, Units.val_one, Int.cast_one, one_mul]

lemma constant (hn : Even n) (hζ : IsPrimitiveRoot ζ (n+1))
    {a b : Fin (n+1)} (ha : a ≠ 0) (hb : b ≠ 0) : transform ζ a = transform ζ b := by
  rw [value hn hζ, value hn hζ, same_nonzero (Equiv.addRight a) (Equiv.addRight b)
    (by simpa using ha) (by simpa using hb)]

end
end Mo385398Minor

namespace Mo385398Minor
open Finset Equiv Mo385398Frequency
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ζ : ℂ}

def mass (ζ : ℂ) (a : Fin (n+1)) : ℂ :=
  ∑ f : E n → Fin (n+1), if residue f = a then W ζ f else 0

lemma invert (hζ : IsPrimitiveRoot ζ (n+1)) (a : Fin (n+1)) :
    (∑ t : Fin (n+1), transform ζ t * conj ((ζ^a.val)^t.val)) =
      ((n+1 : ℕ) : ℂ) * mass ζ a := by
  simp only [transform, mass, sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← mul_sum, char_sum hζ _ _ (residue f).isLt a.isLt]
  simp only [Fin.val_inj]
  split <;> simp [mul_comm]

lemma isolate (hn : Even n) (hζ : IsPrimitiveRoot ζ (n+1))
    (a b : Fin (n+1)) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((n+1 : ℕ) : ℂ) * mass ζ b = transform ζ (0 : Fin (n+1)) - transform ζ a := by
  have hz : (∑ t : Fin (n+1), conj ((ζ^b.val)^t.val)) = 0 := by
    have h := char_sum hζ 0 b.val (Nat.succ_pos n) b.isLt
    simpa only [pow_zero, one_pow, one_mul, if_neg (Ne.symm (Fin.val_ne_zero_iff.mpr hb))] using h
  rw [← invert hζ, ← sub_zero (∑ t : Fin (n+1), transform ζ t * _),
    ← mul_zero (transform ζ a), ← hz, mul_sum, ← sum_sub_distrib]
  rw [sum_eq_single 0]
  · simp
  · intro t _ ht
    rw [constant hn hζ ht ha, sub_self]
  · simp

theorem uniform (hn : Even n) (hζ : IsPrimitiveRoot ζ (n+1)) (a b : Fin (n+1))
    (ha : a ≠ 0) (hb : b ≠ 0) : mass ζ a = mass ζ b := by
  apply mul_left_cancel₀ (show ((n+1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [isolate hn hζ a a ha ha, isolate hn hζ a b ha hb]

end
end Mo385398Minor

namespace Mo385398Minor
open Finset
open scoped ComplexConjugate
variable {n : ℕ} {ζ : ℂ}

lemma unlabelled (f : E n → Fin (n+1)) (e : E n) (he : (f e).val = 0) :
    Mo385398Frequency.sym (Mo385398Frequency.edge ζ) f = 0 := by
  refine sum_eq_zero (fun σ _ => prod_eq_zero (mem_univ e) ?_)
  simp [Mo385398Frequency.edge, Mo385398Frequency.row, he]

lemma real_mass (ζ : ℂ) (a : Fin (n+1)) :
    (mass ζ a).re = ∑ f : E n → Fin (n+1),
      if residue f = a then ‖Mo385398Frequency.sym (Mo385398Frequency.edge ζ) f‖ ^ 2 else 0 := by
  unfold mass
  rw [Complex.re_sum]
  refine sum_congr rfl (fun f _ => ?_)
  split <;> simp only [W, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re]

end Mo385398Minor

theorem OMA.solution : OMA.R_mo_385398_R1_H1_R1.H2 := by
  intro n ζ hn hp hζ
  constructor
  · intro f h
    rcases h with h | ⟨e,he⟩
    · exact Mo385398Minor.vanish hn hp hζ f h
    · exact Mo385398Minor.unlabelled f e he
  · intro a b ha hb
    have h := congrArg Complex.re (Mo385398Minor.uniform hn hζ a b ha hb)
    rw [Mo385398Minor.real_mass, Mo385398Minor.real_mass] at h
    exact h
