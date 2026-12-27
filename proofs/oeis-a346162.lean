import OMAStatements.S_oeis_a346162

namespace TangentProof
open Polynomial

def O : ℕ → ℕ | 0 => 1 | n+1 => (2*n+1)*O n
lemma O_s (n : ℕ) : O (n+1) = (2*n+1)*O n := rfl
lemma O_pos (n : ℕ) : 0 < O n := by induction n with | zero => decide | succ n ih => rw [O_s]; positivity
lemma O_prod (n : ℕ) : O n = ∏ j ∈ Finset.range n, (2*j+1) := by induction n with | zero => simp [O] | succ n ih => rw [O_s, ih, Finset.prod_range_succ, mul_comm]
lemma odd_O (n : ℕ) : Odd (O n) := by induction n with | zero => exact ⟨0,rfl⟩ | succ n ih => exact (show Odd (2*n+1) from ⟨n,rfl⟩).mul ih
lemma dvd_O {n j : ℕ} (h : j < n) : 2*j+1 ∣ O n := by rw [O_prod]; exact Finset.dvd_prod_of_mem (fun j => 2*j+1) (Finset.mem_range.mpr h)
lemma O_df (n : ℕ) : O (n+1) = Nat.doubleFactorial (2*n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [O_s, ih, show 2*(n+1)+1=(2*n+1)+2 by omega, Nat.doubleFactorial_add_two]

def E (n : ℕ) : ℕ := 2^n*n.factorial
lemma E_s (n : ℕ) : E (n+1) = 2*(n+1)*E n := by simp [E, Nat.factorial_succ, pow_succ]; ring
lemma fact_even (n : ℕ) : (2*n).factorial = O n * E n := by
  induction n with
  | zero => decide
  | succ n ih => rw [show 2*(n+1)=2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ, ih, E_s, O_s]; ring
lemma fact_odd (n : ℕ) : (2*n+1).factorial = O (n+1) * E n := by rw [Nat.factorial_succ, fact_even, O_s]; ring

def F (n j : ℕ) : ℚ := (O (n+1):ℚ) * (-1:ℚ)^(n-j) * O (n-j) * E j * ((2*n+1).choose (2*j):ℚ) / (2*j+1)
def V (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n+1), F n j

def moment {K : Type*} [Field K] (N : ℕ) : ℕ → K
  | 0 => N.factorial
  | 1 => 0
  | r+2 => -((r:K)+1)* moment N r / (N-(r:K)-1)

lemma moment_even (r j : ℕ) : moment (2*(r+j)+1) (2*r) = (-1:ℂ)^r * O (r+j+1) * O r * E j := by
  induction r generalizing j with
  | zero => simp [moment, O, fact_odd]
  | succ r ih =>
    rw [show 2*(r+1)=2*r+2 by omega, moment, show r+1+j=r+(j+1) by omega, ih (j+1), E_s, O_s r, pow_succ]
    push_cast
    rw [show (2:ℂ)*(r+(j+1))+1-2*r-1=2*((j:ℂ)+1) by ring]; field_simp

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℂ)
def weight (s : Finset ι) (σ : Equiv.Perm ι) : ℂ := ∏ j ∈ s, A (σ j) j
def total (s : Finset ι) : ℂ := ∑ σ : Equiv.Perm ι, weight A s σ
def tagged (s : Finset ι) (i a : ι) : ℂ := ∑ σ : Equiv.Perm ι, weight A s σ * A (σ i) a

lemma out_eq {s : Finset ι} (i a : ι) (hi : i ∉ s) (ha : a ∉ s) : tagged A s i a = total A (insert a s) := by
  unfold tagged total
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i a : Equiv.Perm ι))
  intro σ
  change weight A s σ * A (σ i) a = ∏ j ∈ insert a s, A (σ (Equiv.swap i a j)) j
  rw [Finset.prod_insert ha, Equiv.swap_apply_right, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by rintro rfl; contradiction
  have hja : j ≠ a := by rintro rfl; contradiction
  rw [Equiv.swap_apply_of_ne_of_ne hji hja]

lemma in_eq {s : Finset ι} {i a : ι} (hi : i ∈ s) (ha : a ∉ s) (c : ℂ)
    (hc : ∀ x, A x i * A x a = 1 + c * (A x a - A x i)) :
    tagged A s i a = total A (s.erase i) + c * (total A (insert a (s.erase i)) - total A s) := by
  have hni : i ∉ s.erase i := Finset.notMem_erase _ _
  have hna : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
  rw [← out_eq A i a hni hna]
  have h' : tagged A (s.erase i) i i = total A s := by rw [out_eq A i i hni hni, Finset.insert_erase hi]
  rw [← h']
  unfold tagged total
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hs : weight A s σ = A (σ i) i * weight A (s.erase i) σ := (Finset.mul_prod_erase s (fun j => A (σ j) j) hi).symm
  rw [hs]
  linear_combination weight A (s.erase i) σ * hc (σ i)

lemma row_total (s : Finset ι) (a : ι) (h : ∑ x, A x a = 0) : ∑ i, tagged A s i a = 0 := by
  unfold tagged
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  rw [← Finset.mul_sum, Equiv.sum_comp σ (fun x => A x a), h, mul_zero]

lemma total_formula (hsum : ∀ a, ∑ x, A x a = 0) (hmerge : ∀ a b : ι, a ≠ b → ∃ c : ℂ, ∀ x, A x b * A x a = 1 + c * (A x a - A x b)) (s : Finset ι) : total A s = moment (Fintype.card ι) s.card := by
  generalize hr : s.card = r
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    cases r with
    | zero => rw [Finset.card_eq_zero.mp hr]; simp [total, weight, moment, Fintype.card_perm]
    | succ r =>
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      let t := s.erase a
      have hta : a ∉ t := Finset.notMem_erase _ _
      have htc : t.card = r := by simp [t, Finset.card_erase_of_mem ha, hr]
      have hts : insert a t = s := Finset.insert_erase ha
      have hlt : r < Fintype.card ι := by have := Finset.card_le_univ s; omega
      have hin : ∀ i ∈ t, tagged A t i a = moment (Fintype.card ι) (r-1) := by
        intro i hi
        obtain ⟨c, hc⟩ := hmerge a i (fun hh => hta (hh ▸ hi))
        have hcard : (t.erase i).card = r-1 := by rw [Finset.card_erase_of_mem hi, htc]
        have hpos := Finset.card_pos.mpr ⟨i,hi⟩
        have hcard' : (insert a (t.erase i)).card = r := by rw [Finset.card_insert_of_notMem (fun hh => hta (Finset.mem_of_mem_erase hh)), hcard]; omega
        rw [in_eq A hi hta c hc, ih (r-1) (by omega) _ hcard, ih r (by omega) _ hcard', ih r (by omega) _ htc, sub_self, mul_zero, add_zero]
      have hout : ∀ i ∈ tᶜ, tagged A t i a = total A s := by intro i hi; rw [out_eq A i a (Finset.mem_compl.mp hi) hta, hts]
      have hz := row_total A t a (hsum a)
      rw [← Finset.sum_add_sum_compl t, Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_compl, htc, Nat.cast_sub hlt.le] at hz
      have hn : (Fintype.card ι : ℂ) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
      cases r with
      | zero => simp [moment] at hz ⊢; exact hz.resolve_left (by simpa using hn)
      | succ r =>
        simp only [Nat.cast_succ, Nat.succ_sub_one] at hz hn
        rw [moment, eq_div_iff (by rwa [sub_sub] : (Fintype.card ι : ℂ) - r - 1 ≠ 0)]
        linear_combination hz
end

section
variable {K : Type*} [Field K] [CharZero K] (D : K[X] →ₗ[K] K)
lemma integrate_diff (hD : ∀ k c, D (monomial k c) = c / (k+1)) (p : K[X]) : D (derivative p) = eval 1 p - eval 0 p := by
  induction p using Polynomial.induction_on' with
  | add p q h k => simp [h, k]; ring
  | monomial i c =>
    cases i with
    | zero => simp
    | succ i => simp [hD, eval_monomial]; field_simp

variable {m : ℕ} (A : Fin (m+1) → Fin m → K)
def shift {P : Type*} [Sub P] [Mul P] (c : K → P) (x : P) (i : Fin (m+1)) (j : Fin m) := c (A i j) - x * c (A 0 j)

lemma swapped_prod (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (∏ j, shift A C X (Equiv.swap 0 (σ i).succ (σ j).succ) j) = (1-X) * C (A 0 i) * ∏ j ∈ Finset.univ.erase i, shift A C X (σ j).succ j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => shift A C X (Equiv.swap 0 (σ i).succ (σ j).succ) j) (Finset.mem_univ i), Equiv.swap_apply_right]
  congr 1
  · dsimp [shift]; ring
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' : (σ j).succ ≠ (σ i).succ := fun h => Finset.ne_of_mem_erase hj (σ.injective (Fin.succ_injective _ h))
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hj']

lemma decompose_shift :
    (∑ σ : Equiv.Perm (Fin (m+1)), ∏ j : Fin m, shift A C X (σ j.succ) j) =
      ∑ τ : Equiv.Perm (Fin m), derivative ((X-1) * ∏ j : Fin m, shift A C X (τ j).succ j) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Fin.sum_univ_succ, ← Equiv.sum_comp τ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, swapped_prod, derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul, derivative_prod_finset]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [shift]; ring

lemma minor_formula (hd : ∀ p : K[X], D (derivative p) = eval 1 p - eval 0 p) : (Matrix.of fun i j => A i.succ j).permanent = D (∑ σ : Equiv.Perm (Fin (m+1)), ∏ j : Fin m, shift A C X (σ j.succ) j) := by
  rw [decompose_shift, map_sum, Matrix.permanent]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hd]
  simp [eval_prod, shift]

lemma shift_expand (hd : ∀ k c, D (monomial k c) = c / (k+1)) (σ : Equiv.Perm (Fin (m+1))) : D (∏ j : Fin m, shift A C X (σ j.succ) j) = ∑ s : Finset (Fin m), (∏ j ∈ s, -A 0 j) * (∏ j ∈ sᶜ, A (σ j.succ) j) / (s.card+1) := by
  classical
  unfold shift
  simp_rw [sub_eq_add_neg, add_comm (C _), Finset.prod_add]
  rw [map_sum]
  simp only [Finset.powerset_univ, Finset.compl_eq_univ_sdiff]
  apply Finset.sum_congr rfl
  intro s _
  simp only [← mul_neg, ← C_neg, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [mul_assoc, ← map_mul, mul_comm, C_mul_X_pow_eq_monomial, hd]

lemma row_coeff (k : ℕ) (hk : k ≤ m) : (∏ j : Fin m, (X - C (A 0 j))).coeff (m-k) = ∑ s ∈ Finset.univ.powersetCard k, ∏ j ∈ s, -A 0 j := by
  simp_rw [sub_eq_add_neg, ← C_neg]
  rw [Finset.prod_eq_multiset_prod]
  change (Multiset.map ((fun x : K => X + C x) ∘ (fun j : Fin m => -A 0 j)) _).prod.coeff (m-k) = _
  rw [← Multiset.map_map, Multiset.prod_X_add_C_coeff, Finset.esymm_map_val]
  · simp [Nat.sub_sub_self hk]
  · simp

lemma expand_total (M : ℕ → K) (hM : ∀ s : Finset (Fin m), (∑ σ : Equiv.Perm (Fin (m+1)), ∏ j ∈ s, A (σ j.succ) j) = M s.card) : (Matrix.of fun i j => A i.succ j).permanent = ∑ k ∈ Finset.range (m+1), (∏ j : Fin m, (X - C (A 0 j))).coeff (m-k) * M (m-k) / (k+1) := by
  let D : K[X] →ₗ[K] K := Polynomial.lsum fun (i : ℕ) => ((i:K)+1)⁻¹ • (LinearMap.id : K →ₗ[K] K)
  have hD (k : ℕ) (c : K) : D (monomial k c) = c / (k+1) := by simp [D, div_eq_mul_inv, mul_comm]
  rw [minor_formula D A (integrate_diff D hD), map_sum]; simp_rw [shift_expand D A hD]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, hM, Finset.card_compl, Fintype.card_fin]
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by simpa using hk
  rw [row_coeff A k hk', Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(Finset.mem_powersetCard.mp ht).2]
end

open Complex
section
variable {N : ℕ} {ζ : ℂ}
lemma root_factors (h : IsPrimitiveRoot ζ N) (hN : N ≠ 0) (x : ℂ) : (∏ i : Fin N, (x - ζ^i.val)) = x^N - 1 := by
  have H := (IsAlgClosed.splits (X^N - 1 : ℂ[X])).eval_eq_prod_roots_of_monic (monic_X_pow_sub_C (1:ℂ) hN) x
  have hr := h.nthRoots_eq (one_pow N : (1:ℂ)^N = 1)
  change (X^N-1 : ℂ[X]).roots = _ at hr
  rw [hr, Multiset.map_map] at H
  rw [Fin.prod_univ_eq_prod_range (fun k => x - ζ^k)]
  simpa [Function.comp_def, Finset.prod_eq_multiset_prod] using H.symm

lemma scaled_factors (h : IsPrimitiveRoot ζ N) (hN : N ≠ 0) (x y : ℂ) : (∏ i : Fin N, (x - y*ζ^i.val)) = x^N - y^N := by
  by_cases hy : y = 0
  · simp [hy, zero_pow hN]
  have hf (i : Fin N) : x-y*ζ^i.val = y*(x/y-ζ^i.val) := by field_simp
  simp_rw [hf, Finset.prod_mul_distrib, root_factors h hN, div_pow]
  simp; field_simp

abbrev cay {K : Type*} [Field K] (z : K) := (z-1)/(z+1)
lemma denom {n : ℕ} (h : IsPrimitiveRoot ζ (2*n+1)) (k : ℕ) : ζ^k+1 ≠ 0 := by
  intro hf
  have he : ζ^k = -1 := by linear_combination hf
  have hz : (ζ^k)^(2*n+1) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]
  rw [he, pow_succ, pow_mul] at hz
  norm_num at hz

lemma cayley_row_polynomial (n : ℕ) (h : IsPrimitiveRoot ζ (2*n+1)) :
    (2:ℂ[X])*X*(∏ j : Fin (2*n), (X-C (cay (ζ^j.succ.val)))) = (1+X)^(2*n+1)-(1-X)^(2*n+1) := by
  have hn : 2*n+1 ≠ 0 := by omega
  have hprod : ∏ i : Fin (2*n+1), (1+ζ^i.val) = 2 := by
    convert scaled_factors h hn 1 (-1) using 1 <;> norm_num [pow_succ, pow_mul]
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_ofNat, eval_X, eval_prod, eval_sub, eval_C, eval_pow, eval_add, eval_one]
  have heq := scaled_factors h hn (1+x) (1-x)
  have hh (i : Fin (2*n+1)) : (1+x) - (1-x)*ζ^i.val = (1+ζ^i.val)*(x-cay (ζ^i.val)) := by
    unfold cay
    field_simp [denom h]; ring
  simp_rw [hh] at heq
  rw [Finset.prod_mul_distrib, hprod, Fin.prod_univ_succ] at heq
  simpa [cay, mul_assoc] using heq

lemma sum_shift (h : IsPrimitiveRoot ζ N) {v : ℂ} (hv : v^N=1) (f : ℂ → ℂ) : ∑ i : Fin N, f (ζ^i.val*v) = ((nthRoots N (1:ℂ)).map f).sum := by
  rw [h.nthRoots_eq hv, Multiset.map_map, Fin.sum_univ_eq_sum_range (fun i => f (ζ^i*v))]
  rfl

lemma cay_sum {n : ℕ} (h : IsPrimitiveRoot ζ (2*n+1)) (j : Fin (2*n+1)) : ∑ i : Fin (2*n+1), cay (ζ^(i.val+j.val)) = 0 := by
  have hh : (ζ^j.val)^(2*n+1) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]
  simp_rw [pow_add]
  rw [sum_shift h hh]
  have h₁ := sum_shift h (one_pow (2*n+1) : (1:ℂ)^(2*n+1)=1) cay
  have h₂ := sum_shift h.inv (one_pow (2*n+1) : (1:ℂ)^(2*n+1)=1) cay
  simp only [mul_one, inv_pow] at h₁ h₂
  have hc (k : ℕ) : cay (ζ^k)⁻¹ = -cay (ζ^k) := by
    have hz := pow_ne_zero k (h.ne_zero (by omega : 2*n+1 ≠ 0))
    unfold cay
    field_simp [hz, denom h, add_comm 1 (ζ^k)] <;> ring
  simp_rw [hc, Finset.sum_neg_distrib, h₁] at h₂
  linear_combination -h₂/2

lemma cay_merge {n : ℕ} (h : IsPrimitiveRoot ζ (2*n+1)) (a b : Fin (2*n+1)) (hab : a ≠ b) : ∃ c : ℂ, ∀ x : Fin (2*n+1), cay (ζ^(x.val+b.val)) * cay (ζ^(x.val+a.val)) = 1 + c * (cay (ζ^(x.val+a.val))-cay (ζ^(x.val+b.val))) := by
  refine ⟨(ζ^a.val+ζ^b.val)/(ζ^b.val-ζ^a.val),?_⟩
  intro x
  have hn : ζ^b.val-ζ^a.val ≠ 0 := sub_ne_zero.mpr fun he => hab ((Fin.ext (h.pow_inj b.isLt a.isLt he)).symm)
  unfold cay
  field_simp [denom h, hn]; simp only [pow_add]; ring
end

lemma trig_cay (u : ℝ) : I * (Real.tan u : ℂ) = cay (exp (2*(u:ℂ)*I)) := by
  rw [Complex.ofReal_tan, Complex.tan, Complex.sin, Complex.cos]
  have h : exp (2*(u:ℂ)*I) = exp (u*I) ^ 2 := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h]
  unfold cay
  rw [show -(↑u:ℂ)*I = -((↑u:ℂ)*I) by ring, exp_neg]
  generalize hz : exp ((↑u:ℂ)*I) = z
  have h0 : z ≠ 0 := hz ▸ Complex.exp_ne_zero _
  have hd : (z + z⁻¹)/2 = (z^2+1)/(2*z) := by field_simp
  rw [hd, div_div_eq_mul_div, ← mul_div_assoc]
  congr 1
  field_simp
  linear_combination (z^2-1)*(-I_sq)

lemma base_entry (n : ℕ) (j k : Fin (2*n)) : I * (Real.tan (Real.pi * (((j.val : ℝ)+1)+((k.val:ℝ)+1)) / (2*(n:ℝ)+1)) : ℂ) = cay ((exp (2*Real.pi*I / ((2*n+1:ℕ):ℂ))) ^ (j.succ.val+k.succ.val)) := by
  rw [trig_cay, ← Complex.exp_nat_mul]
  congr 2
  simp [Fin.val_succ]; ring

lemma root_poly_coeff (n k : ℕ) (hk : k ≤ 2*n) (p : ℂ[X]) (hp : (2:ℂ[X])*X*p = (1+X)^(2*n+1)-(1-X)^(2*n+1)) : p.coeff k = if Even k then ((2*n+1).choose (k+1):ℂ) else 0 := by
  have h := congrArg (fun q : ℂ[X] => q.coeff (k+1)) hp
  have he : (1-X : ℂ[X])^(2*n+1) = -(X+C (-1))^(2*n+1) := by
    rw [show (1-X : ℂ[X]) = -(X+C (-1)) by simp [sub_eq_add_neg], (show Odd (2*n+1) from ⟨n,rfl⟩).neg_pow]
  rw [he, sub_neg_eq_add, add_comm 1 X, ← C_1, coeff_add, coeff_X_add_C_pow, coeff_X_add_C_pow] at h
  rw [show (2:ℂ[X])*X*p = C 2*(X*p) by rw [map_ofNat, mul_assoc], coeff_C_mul, coeff_X_mul] at h
  simp only [one_pow, one_mul] at h
  have hm : 2*n+1-(k+1) = 2*n-k := by omega
  rw [hm] at h
  split_ifs with hk'
  · have hE : Even (2*n-k) := by simpa [Nat.even_sub hk] using hk'
    rw [hE.neg_one_pow] at h; linear_combination h/2
  · have hO : Odd (2*n-k) := by rw [← Nat.not_even_iff_odd, Nat.even_sub hk]; simpa using hk'
    rw [hO.neg_one_pow] at h; linear_combination h/2

lemma reduce_even (f : ℕ → ℂ) (n : ℕ) : (∑ k ∈ Finset.range (2*n+1), if Even k then f (k/2) else 0) = ∑ j ∈ Finset.range (n+1), f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2*(n+1)+1=2*n+1+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ _ (2*n+1), ih, Finset.sum_range_succ f (n+1)]; simp [show 2*n+1+1=2*(n+1) by omega]

lemma binomial_eval (n : ℕ) (p : ℂ[X]) (hp : ∀ k ≤ 2*n, p.coeff k = if Even k then ((2*n+1).choose (k+1):ℂ) else 0) :
    (∑ k ∈ Finset.range (2*n+1), p.coeff (2*n-k) * moment (2*n+1) (2*n-k) / (↑k+1)) = (V n : ℂ) := by
  unfold V; push_cast
  rw [← reduce_even (fun j => (F n j:ℂ)) n]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ 2*n := by simpa using hk
  rw [hp _ (Nat.sub_le _ _)]
  by_cases he : Even k
  · obtain ⟨j,rfl⟩ := he
    have hj : j ≤ n := by omega
    have he' : 2*n-(j+j)=2*(n-j) := by omega
    have hm := moment_even (n-j) j
    rw [Nat.sub_add_cancel hj] at hm
    have hc := Nat.choose_symm (show j+j ≤ 2*n+1 by omega)
    rw [show 2*n+1-(j+j)=2*(n-j)+1 by omega] at hc
    rw [he', if_pos (even_two_mul _), hm, hc, if_pos (show Even (j+j) from ⟨j,rfl⟩), show (j+j)/2=j by omega]
    unfold F; push_cast; rw [two_mul j]; ring
  · rw [if_neg he, if_neg (by simpa [Nat.even_sub hkn] using he), zero_mul, zero_div]

lemma evaluate (n : ℕ) : OMA.S_oeis_a346162.a n = V n := by
  let ζ := exp (2*Real.pi*I / ((2*n+1:ℕ):ℂ))
  have hz : IsPrimitiveRoot ζ (2*n+1) := by convert Complex.isPrimitiveRoot_exp (2*n+1) (by omega) using 1
  let A (i j : Fin (2*n+1)) := cay (ζ^(i.val+j.val))
  let B (i : Fin (2*n+1)) (j : Fin (2*n)) := A i j.succ
  have hM (s : Finset (Fin (2*n))) : (∑ σ : Equiv.Perm (Fin (2*n+1)), ∏ j ∈ s, B (σ j.succ) j) = moment (2*n+1) s.card := by
    simpa [total, weight, B] using total_formula A (cay_sum hz) (cay_merge hz) (s.map (Fin.succEmb _))
  have hval : (OMA.S_oeis_a346162.a n : ℂ) = (Matrix.of fun i j => B i.succ j).permanent := by
    simp only [OMA.S_oeis_a346162.a, Matrix.permanent, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, B, A, ζ, ← base_entry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, I_sq, Finset.mul_sum]
  have hc (k : ℕ) (hk : k ≤ 2*n) := root_poly_coeff n k hk _ (cayley_row_polynomial n hz)
  apply Complex.ofReal_injective
  rw [hval, expand_total B (moment (2*n+1)) hM]
  simpa [B,A] using binomial_eval n _ hc

def W (n r : ℕ) : ℚ := ((n+1).factorial:ℚ)*2^(n-r) / (r.factorial * (O (n-r+1) : ℚ))
def H (n : ℕ) : ℚ := ∑ r ∈ Finset.range (n+1), (-1:ℚ)^r * W n r / (2*r+1)
lemma W_top (n : ℕ) : W n n = n+1 := by simp [W, O, Nat.factorial_succ, Nat.cast_succ]; field_simp

lemma W_step {n r : ℕ} (hr : r < n) : (2*(r:ℚ)+2)* W n (r+1) = (2*(n-r:ℚ)+1)*W n r := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
  subst n
  unfold W
  rw [show r+1+q-(r+1)=q by omega, show r+1+q-r=q+1 by omega, O_s (q+1), Nat.factorial_succ r, pow_succ]
  push_cast
  have ho := O_pos (q+1)
  have ho' : (O (q+1) : ℚ) ≠ 0 := by positivity
  field_simp; ring

lemma W_vert {n r : ℕ} (hr : r ≤ n) : 2*(n+2:ℚ)* W n r = (2*(n+1-r:ℚ)+1)*W (n+1) r := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold W
  rw [show r+q+1-r = q+1 by omega, show r+q-r=q by omega, pow_succ, Nat.factorial_succ (r+q+1), O_s (q+1)]
  push_cast
  have ho := O_pos (q+1)
  have ho' : (O (q+1) : ℚ) ≠ 0 := by positivity
  field_simp; ring

lemma alt_prefix (n k : ℕ) (hk : k ≤ n) : (2*(n:ℚ)+1) * (∑ r ∈ Finset.range (k+1), (-1:ℚ)^r*W n r) = (-1:ℚ)^k * (2*(n-k:ℚ)+1)*W n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega), pow_succ]
    push_cast
    linear_combination -((-1:ℚ)^k) * W_step (n:=n) (r:=k) (by omega)

lemma H_succ (n : ℕ) : H (n+1) = H n + (-1:ℚ)^(n+1)/(2*n+3) := by
  let t (r : ℕ) : ℚ := (-1:ℚ)^r*W (n+1) r
  have he (r : ℕ) (hr : r ∈ Finset.range (n+1)) : (-1:ℚ)^r * W (n+1) r / (2*r+1) = (-1:ℚ)^r * W n r / (2*r+1) + t r / (2*(n+2)) := by
    dsimp [t]; field_simp
    linear_combination -W_vert (n:=n) (r:=r) (by simpa using hr)
  have ha := alt_prefix (n+1) (n+1) (le_refl _)
  change _ * (∑ r ∈ Finset.range (n+1+1), t r) = _ at ha
  rw [Finset.sum_range_succ, W_top] at ha
  simp only [Nat.cast_succ, sub_self, mul_zero, zero_add, mul_one] at ha
  unfold H
  rw [Finset.sum_range_succ, Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.sum_div, W_top]
  dsimp [t] at ha
  rw [W_top] at ha
  push_cast at ha ⊢
  dsimp [t]; rw [show (2:ℚ)*(n+1)+1=2*n+3 by ring]
  field_simp
  linear_combination ha

lemma FW (r j : ℕ) : (r+j+1:ℚ)* F (r+j) j = (O (r+j+1):ℚ)^2 * (-1)^r*W (r+j) r / (2*r+1) := by
  unfold F W
  rw [show r+j-j = r by omega, show r+j-r=j by omega]
  have hc := Nat.choose_mul_factorial_mul_factorial (show 2*j ≤ 2*(r+j)+1 by omega)
  rw [show 2*(r+j)+1-2*j=2*r+1 by omega, fact_even, fact_odd, fact_odd] at hc
  have hc' : (((2*(r+j)+1).choose (2*j):ℚ)*(O j*E j)*(O (r+1)*E r)) = O (r+j+1)*E (r+j) := by exact_mod_cast hc
  rw [O_s r] at hc'
  push_cast at hc' ⊢
  rw [Nat.factorial_succ (r+j), O_s j]
  have hc2 : (↑((2*(r+j)+1).choose (2*j)):ℚ)* O j * E j * (2*r+1)*O r*r.factorial = O (r+j+1)*2^j*(r+j).factorial := by
    unfold E at hc' ⊢; push_cast at hc' ⊢; rw [pow_add] at hc'
    apply mul_left_cancel₀ (show (2:ℚ)^r ≠ 0 by positivity)
    linear_combination hc'
  push_cast
  have hoj := O_pos j
  have hn' : (O j:ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (O (r+j+1):ℚ)*hc2

lemma VH (n : ℕ) : (n+1:ℚ)*V n = (O (n+1):ℚ)^2*H n := by
  unfold V H
  simp only [Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => (n+1:ℚ)*F n j) (n+1)]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r ≤ n := by simpa using hr
  have he := FW r (n-r)
  rw [Nat.add_sub_of_le hr'] at he
  rw [show n+1-1-r=n-r by omega]
  convert he using 1 <;> push_cast [Nat.cast_sub hr'] <;> ring

lemma H_pos (n : ℕ) : 0 < H n := by
  suffices p : ∀ k, 0 < H (2*k+1) ∧ 0 < H (2*k) by
    rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
    · simpa [h,two_mul] using (p k).2
    · simpa [h,two_mul] using (p k).1
  intro k
  induction k with
  | zero => norm_num [H, W, O, Finset.sum_range_succ, Nat.factorial_succ]
  | succ k ih =>
    have he : H (2*(k+1)) = H (2*k+1) + 1 / (2*(2*k+1:ℚ)+3) := by
      rw [show 2*(k+1)=2*k+1+1 by omega, H_succ]; push_cast; simp [pow_succ,pow_mul]
    rw [H_succ, he, (show Odd (2*(k+1)+1) from ⟨k+1,rfl⟩).neg_one_pow]; push_cast
    constructor
    · have ht : 1/(2*(2*((k:ℚ)+1))+3) < 1/(2*(2*k+1)+3) := by apply one_div_lt_one_div_of_lt <;> first | positivity | linarith
      rw [neg_div, add_assoc, ← sub_eq_add_neg]; exact add_pos ih.1 (sub_pos.mpr ht)
    · positivity [ih.1]

lemma H_int (n : ℕ) : ∃ z : ℤ, (O (n+1):ℚ)*H n = z := by
  induction n with
  | zero => exact ⟨1, by norm_num [H, W, O]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(2*n+3:ℤ)*z+(-1)^(n+1)*O (n+1),?_⟩
    rw [O_s (n+1), H_succ]
    push_cast
    rw [show (2:ℚ)*(n+1)+1=2*n+3 by ring]
    field_simp
    linear_combination (2*n+3:ℚ)*hz

def L (n j : ℕ) : ℕ := (O n * (2*n+1).choose (2*j))/(2*j+1)
lemma L_spec {n j : ℕ} (hj : j ≤ n) : L n j * (2*j+1) = O n * (2*n+1).choose (2*j) := by
  apply Nat.div_mul_cancel
  rcases hj.eq_or_lt with rfl|hh
  · simp
  · exact dvd_mul_of_dvd_left (dvd_O hh) _

def Z (n j : ℕ) : ℤ := (-1:ℤ)^(n-j) * O (n-j) * E j * L n j
lemma F_eq {n j : ℕ} (hj : j ≤ n) : F n j = (2*n+1:ℚ) * Z n j := by
  have h : (L n j:ℚ)*(2*j+1) = O n * ((2*n+1).choose (2*j):ℚ) := by exact_mod_cast L_spec hj
  unfold F Z; rw [O_s]; push_cast
  apply (div_eq_iff (by positivity)).2
  linear_combination -(2*n+1:ℚ)*(-1)^(n-j)* O (n-j)*E j*h

lemma mod_sum (n : ℕ) (hn : 0 < n) : Int.ModEq 4 (∑ j ∈ Finset.range (n+1), Z n j) 1 := by
  have h4 : (4:ZMod 4)=0 := by decide
  have tail (j : ℕ) : (Z n (j+2):ZMod 4) = 0 := by simp [Z, E, pow_add]; ring_nf; simp [h4]
  have first : (Z n 0:ZMod 4) = (-1)^n := by
    obtain ⟨z,hz⟩ := odd_O n
    simp [Z, L, E, hz]; ring_nf; simp [h4]
  have hl := L_spec (n:=n) (j:=1) (by omega)
  have hc : (2*n+1).choose 2 = (2*n+1)*n := by rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]; rw [mul_comm 2 n, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp only [Nat.mul_one] at hl
  rw [hc] at hl
  have hh : (L n 1:ZMod 4)*(2+1) = O n*((2*n+1)*n:ZMod 4) := by exact_mod_cast congrArg (fun k : ℕ => (k:ZMod 4)) hl
  obtain ⟨i,hi⟩ := odd_O n
  obtain ⟨k,hk⟩ := odd_O (n-1)
  have hsign (k : ℕ) : 2*(-1:ZMod 4)^k = 2 := by induction k with | zero => simp | succ k ih => rw [pow_succ, ← mul_assoc, ih]; decide
  have hs : (Z n 1:ZMod 4) = 2*n := by
    simp [Z, E, hk]
    rw [show (-1:ZMod 4)^(n-1)*(2*k+1)*2 = 2*(2*k+1) by rw [mul_right_comm, mul_comm ((-1:ZMod 4)^_) 2, hsign]]
    rw [hi] at hh; push_cast at hh
    calc
      _ = 2*((L n 1:ZMod 4)*(2+1)) := by ring_nf; simp [h4, show (6:ZMod 4)=2 by decide]
      _ = _ := by rw [hh]; ring_nf; simp [h4, show (8:ZMod 4)=0 by decide]
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  push_cast
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show k+1+1 = 2+k by omega, Finset.sum_range_add]
  simp only [add_comm 2, tail, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_one, first, hs]
  have last (m : ℕ) : (-1:ZMod 4)^m + 2*m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.cast_succ]; linear_combination -ih + (m:ZMod 4)*h4
  exact last _

lemma integer_value (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, m % 4 = 1 ∧ OMA.S_oeis_a346162.a n = (2*n+1:ℝ)*m := by
  let z := ∑ j ∈ Finset.range (n+1), Z n j
  have he : V n = (2*n+1:ℚ)*z := by unfold V z; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => F_eq (by simpa using hj)
  have h' := VH n
  rw [he] at h'
  have hh : 0 < (O (n+1):ℚ)^2*H n := by have := O_pos (n+1); have := H_pos n; positivity
  rw [← h'] at hh
  have hp : (0:ℚ) < z := pos_of_mul_pos_right (pos_of_mul_pos_right hh (by positivity)) (by positivity)
  have hz : 0 ≤ z := by exact_mod_cast hp.le
  have hc : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  have hm : z % 4 = 1 := by simpa [Int.ModEq] using mod_sum n hn
  refine ⟨z.toNat, by omega, ?_⟩
  have hr : (V n : ℝ) = (2*n+1:ℝ)*z := by exact_mod_cast he
  have hcr : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hc
  rw [evaluate, hr, hcr]

end TangentProof
open TangentProof

theorem OMA.solution : type_of% @OMA.S_oeis_a346162.main := by
  refine ⟨integer_value, ?_⟩
  intro n hn
  obtain ⟨m, _, hm⟩ := integer_value n hn
  let A : ℤ := (2*n+1:ℤ)*m
  have hA : OMA.S_oeis_a346162.a n = A := by simpa [A] using hm
  obtain ⟨z,hz⟩ := H_int n
  have he := VH n
  rw [pow_two, mul_assoc, hz, O_df] at he
  refine ⟨A,hA,z,?_⟩
  have hq : (A:ℚ) = V n := by
    have hr : (A:ℝ) = (V n : ℝ) := hA.symm.trans (evaluate n)
    exact_mod_cast hr
  rw [← hq] at he
  exact_mod_cast he