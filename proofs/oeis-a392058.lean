import OMAStatements.S_oeis_a392058

-- Credit: @VestigeClub (first proof, #45951), @scsa007316 (#224714), @czm111111 (shorter proof).
-- Source: https://oeis.org/A392058 and https://oeis.org/A233335.

/-!
Keep the factorial coefficient and substitution lemmas of #45951.
Use a single array of derivatives after substitution. Once the
lower-index terms in the convolution agree, one cell determines
the next one in either direction. This lets us start from the
first column for existence and the first row for uniqueness.
-/

namespace OMA.P392058

open OMA.S_oeis_a392058 PowerSeries

noncomputable abbrev D := d⁄dX ℚ

noncomputable def val (F : ℚ⟦X⟧) (n : ℕ) : ℚ :=
  (n.factorial : ℚ)*coeff n F

lemma fac_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'

lemma v_zero (F : ℚ⟦X⟧) : val F 0=constantCoeff F := by simp [val]

lemma ext_v {F L : ℚ⟦X⟧} (h : ∀ n, val F n=val L n) : F=L := by
  ext n
  exact (mul_left_cancel₀ (fac_ne n)) (h n)

lemma v_der (F : ℚ⟦X⟧) (n : ℕ) : val (D F) n = val F (n+1) := by
  simp only [val,coeff_derivative,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma v_exp (n : ℕ) : val (exp ℚ) n=1 := by
  simp [val,coeff_exp]
  exact mul_inv_cancel₀ (fac_ne n)

lemma product (F L : ℚ⟦X⟧) (n : ℕ) : val (F*L) n =
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ)*val F j*val L (n-j) := by
  rw [val,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j L) n,Finset.mul_sum]
  simp only [val]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤n := by have h := Finset.mem_range.1 hj; omega
  have h : (n.choose j : ℚ)*(j.factorial : ℚ)*((n-j).factorial : ℚ)=(n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [← h]
  ring

lemma product_der (S R : ℚ⟦X⟧) (k : ℕ) : val (D (S*R)) k =
    val R (k+1)*val S 0 +
      ∑ j ∈ Finset.range (k+1), ((k+1).choose j : ℚ)*val R j*val S (k+1-j) := by
  rw [v_der,mul_comm S R,product,Finset.sum_range_succ]
  simp [add_comm]

lemma zero_entry (k : ℕ) : entry 0 k=1 := by rw [entry]

lemma next_entry (n k : ℕ) : entry (n+1) k=entry n (k+1) +
    ∑ j ∈ Finset.range (k+1), (k+1).choose j * entry n j * entry (k-j) 0 := by
  rw [entry,Fin.sum_univ_eq_sum_range (fun j => (k+1).choose j * entry n j * entry (k-j) 0) (k+1)]

lemma cc_primitive (S : ℚ⟦X⟧) : constantCoeff (primitive S)=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [primitive]

lemma d_primitive (S : ℚ⟦X⟧) : D (primitive S) = S⁻¹ := by
  ext n
  simp only [coeff_derivative,primitive,coeff_mk,Nat.cast_succ]
  have hn : (n:ℚ)+1≠0 := by positivity
  field_simp

lemma cc_comp (S F : ℚ⟦X⟧) : constantCoeff (subst (primitive S) F)=constantCoeff F := by
  have hs := HasSubst.of_constantCoeff_zero' (cc_primitive S)
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst' hs,finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro n hn
    simp [coeff_zero_eq_constantCoeff,cc_primitive,zero_pow hn]

lemma comp_step (S : ℚ⟦X⟧) (hs : constantCoeff S=1) (n : ℕ) :
    S*D (subst (primitive S) (D^[n] S)) = subst (primitive S) (D^[n+1] S) := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (cc_primitive S)),d_primitive,Function.iterate_succ_apply']
  have hu := PowerSeries.mul_inv_cancel S (by rw [hs]; norm_num)
  linear_combination (subst (primitive S) (D (D^[n] S)))*hu

noncomputable def T (S : ℚ⟦X⟧) (n k : ℕ) : ℚ :=
  val (D (subst (primitive S) (D^[n] S))) k

lemma column (S : ℚ⟦X⟧) (hs : constantCoeff S = 1) (n : ℕ) :
    T S n 0 = val S (n+1) := by
  have h := congrArg constantCoeff (comp_step S hs n)
  rw [map_mul, hs, one_mul, cc_comp, constantCoeff_iterate_derivative] at h
  rw [T, v_zero]
  exact h

/-- Once the two convolutions agree they cancel. -/
lemma transfer (S : ℚ⟦X⟧) (hs : constantCoeff S = 1) (n k : ℕ)
    (row : ∀ j ≤ k, T S n j = entry n j)
    (col : ∀ i ≤ k, val S (i+1) = entry i 0) :
    T S (n+1) k = entry (n+1) k ↔ T S n (k+1) = entry n (k+1) := by
  unfold T at *
  rw [← comp_step S hs, product_der, v_zero, hs, mul_one, next_entry]
  push_cast
  have cancel {a b c d : ℚ} (h : b = d) : a+b=c+d ↔ a=c := by rw [h,add_left_inj]
  apply cancel
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [row j (by omega), show k+1-j = k-j+1 by omega, col _ (by omega)]

lemma existence : realizes G := by
  have g : constantCoeff G = 1 := by simp [G]
  have col (n : ℕ) : val G (n+1) = entry n 0 := by
    simp only [val,G,coeff_mk]
    field_simp [fac_ne]
  have all (k n : ℕ) : T G n k = entry n k := by
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      cases k with
      | zero => rw [column G g, col]
      | succ k =>
        exact (transfer G g n k (fun j hj => ih j (by omega) n)
          (fun i _ => col i)).mp (ih k (by omega) (n+1))
  refine ⟨g, ext_v ?_⟩
  intro k
  rw [v_exp]
  cases k with
  | zero => rw [v_zero, cc_comp, g]
  | succ k =>
    have h := all k 0
    rw [T, Function.iterate_zero_apply, v_der, zero_entry, Nat.cast_one] at h
    exact h

lemma agree (S : ℚ⟦X⟧) (hs : realizes S) : ∀ n k : ℕ, T S n k = entry n k
  | 0, k => by rw [T, Function.iterate_zero_apply, hs.2, derivative_exp, v_exp, zero_entry, Nat.cast_one]
  | n+1, k => (transfer S hs.1 n k
      (fun j hj => agree S hs n j)
      (fun i hi => (column S hs.1 i).symm.trans (agree S hs i 0))).mpr
        (agree S hs n (k+1))
termination_by n k => (n+k,n)
decreasing_by
  all_goals first
    | apply Prod.Lex.left; omega
    | rw [show n+(k+1)=n.succ+k by omega]; apply Prod.Lex.right; omega

end OMA.P392058

open OMA.P392058

theorem OMA.solution : type_of% @OMA.S_oeis_a392058.main := by
  refine ⟨existence,?_⟩
  intro S hs n
  exact (column S hs.1 n).symm.trans (agree S hs n 0)
