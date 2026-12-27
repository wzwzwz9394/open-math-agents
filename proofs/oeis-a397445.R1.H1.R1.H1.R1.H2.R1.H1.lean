import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @mjkang-estrella

Stefano Spezia's conjecture on the permanent of Krawtchouk matrices
https://oeis.org/A397445 . Statement by @gblacher2. This is the finite
case in the split by @walterreade at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a397445.R1.H1.R1.H1.R1.H2.R1.lean
of the exceptional progression singled out by @brightburrow at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a397445.R1.H1.R1.H1.R1.lean .

The binary digit identities, the normalized partition formula (including
its auxiliary lemmas) and parts of the denominator clearing and valuation
calculation below come directly from @brightburrow's companion proof for
the family of orders two to a power minus four:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a397445.R1.H1.R1.H1.R1.H1.lean .
That proof uses the coefficient identity in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a397445.R1.lean .

Here the minimum need not be the assignment of label zero everywhere.
Write m for the label multiplicities and A for the sum of the products of
the row binomials over assignments with those multiplicities. Up to an
additive constant, the valuation of the corresponding term is

  sum_k m_k (k - v2 (choose (n-1) k)) + 2 v2(A) - sum_k popcount(m_k).

We calculate this minimum using products over blocks of rows. A key has
two components: multiplicities packed in base 512, and the linear term
above. Popcount is subadditive even on arbitrary natural numbers. Thus
the terms above any given grade form an additive family, and grades of
products are bounded below by the sum of the grades.

The blocks pair rows in bit-reversed order. This produces divisibilities
early enough to prune almost all monomials. On joining two blocks, use
a checked lower bound for each sibling to set the precision required of
the other. Equal keys are collected and their new valuations taken before
cutting again. The checker verifies the row permutation and all intermediate
bounds. Exactly one key survives at the lowest grade in each order.
-/

namespace BinaryBlocks
open Finset
private def s2 (x : ℕ) : ℕ := x - padicValNat 2 x.factorial

private lemma s2_step (x : ℕ) : s2 x = s2 (x / 2) + x % 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 x.factorial = padicValNat 2 (x / 2).factorial + x / 2 := by
    rw [← padicValNat_factorial_mul (p := 2) (x / 2), padicValNat_mul_div_factorial]
  have hle := padicValNat_factorial_le 2 (x / 2)
  unfold s2
  omega

private lemma s2_zero : s2 0 = 0 := by simp [s2]

private lemma s2_one : s2 1 = 1 := by rw [s2_step]; simp [s2_zero]
private lemma s2_two : s2 2 = 1 := by rw [s2_step]; simp [s2_one]
private lemma s2_le_of_lt_pow {k x : ℕ} (hx : x < 2 ^ k) : s2 x ≤ k := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this, s2]
  | succ k ih =>
    rw [pow_succ] at hx
    rw [s2_step]
    have h := ih (x := x / 2) (by omega)
    omega
private lemma padicValNat_choose_eq_s2 {N k : ℕ} (hk : k ≤ N) :
    padicValNat 2 (N.choose k) + s2 N = s2 k + s2 (N - k) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : N.choose k * k.factorial * (N - k).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hc0 : N.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hk0 : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hnk0 : (N - k).factorial ≠ 0 := Nat.factorial_ne_zero (N - k)
  have hv := congrArg (padicValNat 2) h1
  rw [padicValNat.mul (mul_ne_zero hc0 hk0) hnk0, padicValNat.mul hc0 hk0] at hv
  have hl1 := padicValNat_factorial_le 2 N
  have hl2 := padicValNat_factorial_le 2 k
  have hl3 := padicValNat_factorial_le 2 (N - k)
  unfold s2
  omega

private lemma padicValNat_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
open scoped BigOperators
open Finset Equiv Matrix Polynomial
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (coeff_explicit)

private lemma krawtchouk_binomial_basis (n : ℕ) (i j : Fin n) :
    krawtchouk n i j = ∑ k ∈ range (j.val + 1),
      if k ≤ i.val then (-2 : ℤ) ^ k * (j.val.choose k : ℤ) *
        ((n - 1 - k).choose (i.val - k) : ℤ) else 0 := by
  let N := n - 1
  have hj : j.val ≤ N := by dsimp [N]; omega
  have hsub : (1 - Polynomial.X : Polynomial ℤ) =
      (Polynomial.C (-2 : ℤ) * Polynomial.X) + (1 + Polynomial.X) := by
    norm_num
    ring
  unfold krawtchouk
  rw [← coeff_explicit, hsub, add_pow (Polynomial.C (-2 : ℤ) * Polynomial.X) (1 + Polynomial.X) j.val,
    Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j.val := by simpa using hk
  have he : (N - j.val) + (j.val - k) = N - k := by omega
  simp only [mul_pow, ← map_pow]
  rw [show (1 + Polynomial.X : Polynomial ℤ) ^ (N - j.val) *
      (Polynomial.C ((-2 : ℤ) ^ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (j.val - k) *
        (j.val.choose k : Polynomial ℤ)) =
      Polynomial.C ((-2 : ℤ) ^ k * (j.val.choose k : ℤ)) *
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ (N - k)) by
    rw [map_mul, ← he, pow_add, map_natCast]
    ac_rfl]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  split_ifs <;> simp [N]

private lemma krawtchouk_div_choose (n : ℕ) (i j : Fin n) :
    (krawtchouk n i j : ℚ) / ((n - 1).choose i.val : ℚ) =
      ∑ r : Fin n, (-2 : ℚ) ^ r.val *
        ((i.val.choose r.val : ℚ) * (j.val.choose r.val : ℚ)) /
        ((n - 1).choose r.val : ℚ) := by
  have hci : ((n - 1).choose i.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i.val ≤ n - 1 by omega)).ne'
  rw [krawtchouk_binomial_basis]
  push_cast
  rw [Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    (-2 : ℚ) ^ r * ((i.val.choose r : ℚ) * (j.val.choose r : ℚ)) / ((n - 1).choose r : ℚ))]
  have hsub : range (j.val + 1) ⊆ range n := Finset.range_mono (by omega)
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro r hr
    have hrn : r < n := Finset.mem_range.mp (hsub hr)
    have hcr : ((n - 1).choose r : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show r ≤ n - 1 by omega)).ne'
    by_cases hri : r ≤ i.val
    · rw [if_pos hri]
      have hmul : ((n - 1).choose r : ℚ) * ((n - 1 - r).choose (i.val - r) : ℚ) =
          ((n - 1).choose i.val : ℚ) * (i.val.choose r : ℚ) := by
        exact_mod_cast (Nat.choose_mul (n := n - 1) (k := i.val) (s := r) hri).symm
      rw [div_eq_div_iff hcr hci]
      calc (-2 : ℚ) ^ r * ((i.val.choose r : ℚ) * (j.val.choose r : ℚ)) * ((n - 1).choose i.val : ℚ)
          = (-2 : ℚ) ^ r * (j.val.choose r : ℚ) * (((n - 1).choose i.val : ℚ) * (i.val.choose r : ℚ)) := by ring
        _ = (-2 : ℚ) ^ r * (j.val.choose r : ℚ) * (((n - 1).choose r : ℚ) * ((n - 1 - r).choose (i.val - r) : ℚ)) := by rw [← hmul]
        _ = (-2 : ℚ) ^ r * (j.val.choose r : ℚ) * ((n - 1 - r).choose (i.val - r) : ℚ) * ((n - 1).choose r : ℚ) := by ring
    · rw [if_neg hri]
      have h0 : i.val.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  · intro r hr hnr
    have hjr : j.val < r := by
      simp only [Finset.mem_range] at hr hnr
      omega
    have h0 : j.val.choose r = 0 := Nat.choose_eq_zero_of_lt hjr
    simp [h0]

private lemma permanent_scale_rows_rat {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) (c : α → ℚ) :
    (Matrix.of fun i j => c i * M i j).permanent = (∏ i, c i) * M.permanent := by
  rw [← Matrix.permanent_transpose (Matrix.of fun i j => c i * M i j),
      ← Matrix.permanent_transpose M]
  unfold Matrix.permanent
  simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib, Finset.mul_sum]

private def mult {n : ℕ} (r : Fin n → Fin n) : Fin n → ℕ :=
  fun t => (Finset.univ.filter fun i : Fin n => r i = t).card

private lemma sum_mult {n : ℕ} (r : Fin n → Fin n) : ∑ t : Fin n, mult r t = n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin n))) (f := r) (fun _ _ => Finset.mem_univ _)
  simpa [mult] using h.symm

private lemma exists_perm_of_mult_eq {n : ℕ} {r₀ r : Fin n → Fin n} (h : mult r = mult r₀) :
    ∃ τ : Equiv.Perm (Fin n), r = r₀ ∘ τ := by
  classical
  have hcard : ∀ t : Fin n,
      Fintype.card {i : Fin n // r i = t} = Fintype.card {i : Fin n // r₀ i = t} := by
    intro t
    have ht := congrFun h t
    simpa [mult, Fintype.card_subtype] using ht
  -- Build τ via sigma equivalence
  let f : ∀ t : Fin n, {i : Fin n // r i = t} ≃ {i : Fin n // r₀ i = t} :=
    fun t => Fintype.equivOfCardEq (hcard t)
  let σ₁ : Fin n ≃ Σ t : Fin n, {i : Fin n // r i = t} :=
    (Equiv.sigmaFiberEquiv r).symm
  let σ₂ : (Σ t : Fin n, {i : Fin n // r₀ i = t}) ≃ Fin n :=
    Equiv.sigmaFiberEquiv r₀
  let τ : Equiv.Perm (Fin n) := (σ₁.trans (Equiv.sigmaCongrRight f)).trans σ₂
  refine ⟨τ, ?_⟩
  funext i
  change r i = r₀ (τ i)
  have hτ : τ i = (f (r i) ⟨i, rfl⟩).val := rfl
  rw [hτ]
  exact (f (r i) ⟨i, rfl⟩).property.symm

private lemma mult_comp_perm {n : ℕ} (r : Fin n → Fin n) (τ : Equiv.Perm (Fin n)) :
    mult (r ∘ τ) = mult r := by
  classical
  funext t
  unfold mult
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact τ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
    simp [hj]

private lemma card_stabilizer_eq {n : ℕ} (r₀ : Fin n → Fin n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => r₀ ∘ π = r₀).card =
      ∏ t : Fin n, (mult r₀ t).factorial := by
  classical
  let Stab := {π : Equiv.Perm (Fin n) // r₀ ∘ π = r₀}
  let ProdPerm := ∀ t : Fin n, Equiv.Perm {i : Fin n // r₀ i = t}
  let toProd (x : Stab) : ProdPerm := fun t =>
    { toFun := fun ⟨i, hi⟩ => ⟨x.val i, by
        have h := congrFun x.property i
        simpa [Function.comp_apply, hi] using h⟩
      invFun := fun ⟨i, hi⟩ => ⟨x.val.symm i, by
        have h := congrFun x.property (x.val.symm i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
        exact h.symm.trans hi⟩
      left_inv := fun ⟨i, _⟩ => by ext; simp
      right_inv := fun ⟨i, _⟩ => by ext; simp }
  let ofProd (g : ProdPerm) : Stab :=
    let σ₁ : Fin n ≃ Σ t : Fin n, {i : Fin n // r₀ i = t} := (Equiv.sigmaFiberEquiv r₀).symm
    let σ₂ : (Σ t : Fin n, {i : Fin n // r₀ i = t}) ≃ Fin n := Equiv.sigmaFiberEquiv r₀
    let π : Equiv.Perm (Fin n) := (σ₁.trans (Equiv.sigmaCongrRight g)).trans σ₂
    ⟨π, by
      funext i
      change r₀ (g (r₀ i) ⟨i, rfl⟩).val = r₀ i
      exact (g (r₀ i) ⟨i, rfl⟩).property⟩
  have e : Stab ≃ ProdPerm :=
    { toFun := toProd
      invFun := ofProd
      left_inv := fun x => by
        ext i
        rfl
      right_inv := fun g => by
        funext t
        ext ⟨i, hi⟩
        subst hi
        rfl }
  have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => r₀ ∘ π = r₀).card =
      Fintype.card Stab := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro t _
  rw [Fintype.card_perm, Fintype.card_subtype]
  rfl

private lemma card_fiber_perm_eq {n : ℕ} {r₀ r : Fin n → Fin n} (h : mult r = mult r₀) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ = r).card =
      ∏ t : Fin n, (mult r₀ t).factorial := by
  classical
  obtain ⟨τ₁, hτ₁⟩ := exists_perm_of_mult_eq h
  rw [← card_stabilizer_eq r₀]
  refine Finset.card_bij (fun τ _ => τ * τ₁⁻¹) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    funext i
    have h1 := congrFun hτ (τ₁.symm i)
    have h2 := congrFun hτ₁ (τ₁.symm i)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] at h1 h2 ⊢
    rw [h1, h2]
  · intro a _ b _ hab
    exact mul_right_cancel hab
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨π * τ₁, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext i
    have h1 := congrFun hπ (τ₁ i)
    have h2 := congrFun hτ₁ i
    simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
    rw [h1, ← h2]

private lemma prod_over_fiber_eq {n : ℕ} {α : Type*} [CommMonoid α]
    (g : Fin n → α) (r : Fin n → Fin n) :
    ∏ i : Fin n, g (r i) = ∏ t : Fin n, g t ^ mult r t := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := r)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.prod_congr rfl
  intro t _
  have h : ∏ i ∈ Finset.univ.filter (fun i => r i = t), g (r i) =
      ∏ _i ∈ Finset.univ.filter (fun i => r i = t), g t := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [h, Finset.prod_const]
  rfl

private lemma sum_over_fiber_eq {n : ℕ} (r : Fin n → Fin n) :
    ∑ i : Fin n, (r i).val = ∑ t : Fin n, t.val * mult r t := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := r)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro t _
  have h : ∑ i ∈ Finset.univ.filter (fun i => r i = t), (r i).val =
      ∑ _i ∈ Finset.univ.filter (fun i => r i = t), t.val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [h, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

private def fiberSum {n : ℕ} (m : Fin n → ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin n => mult r = m),
    ∏ i : Fin n, i.val.choose (r i).val

private lemma perm_choose_eq_fact_mul_fiberSum {n : ℕ} (r₀ : Fin n → Fin n) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r₀ i).val) =
      (∏ t : Fin n, (mult r₀ t).factorial) * fiberSum (mult r₀) := by
  classical
  have hinv : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r₀ i).val) =
      ∑ τ : Equiv.Perm (Fin n), ∏ j : Fin n, j.val.choose (r₀ (τ j)).val := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ ?_
    intro σ
    simp only [Equiv.inv_apply]
    exact Fintype.prod_equiv σ (fun i : Fin n => (σ i).val.choose (r₀ i).val)
      (fun j : Fin n => j.val.choose (r₀ (σ⁻¹ j)).val) (fun i => by simp)
  rw [hinv]
  let F := Finset.univ.filter (fun r : Fin n → Fin n => mult r = mult r₀)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := F) (g := fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ)
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mult_comp_perm r₀ τ⟩)]
  rw [fiberSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hmr : mult r = mult r₀ := (Finset.mem_filter.mp hr).2
  have hconst : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ = r),
      ∏ j : Fin n, j.val.choose (r₀ (τ j)).val =
      ∑ _τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => r₀ ∘ τ = r),
      ∏ j : Fin n, j.val.choose (r j).val := by
    apply Finset.sum_congr rfl
    intro τ hτ
    have hcomp : r₀ ∘ τ = r := (Finset.mem_filter.mp hτ).2
    apply Finset.prod_congr rfl
    intro j _
    rw [← congrFun hcomp j]
    rfl
  rw [hconst, Finset.sum_const, smul_eq_mul, card_fiber_perm_eq hmr]

private lemma normalized_permanent_partition_formula (n : ℕ) :
    let N : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => (krawtchouk n i j : ℚ) / ((n - 1).choose i.val : ℚ)
    let M : Finset (Fin n → ℕ) := Finset.univ.image mult
    N.permanent = ∑ m ∈ M,
      (-2 : ℚ) ^ (∑ t : Fin n, t.val * m t) *
        ((∏ t : Fin n, (m t).factorial : ℕ) : ℚ) *
        ((fiberSum m : ℕ) : ℚ) ^ 2 /
        ((∏ t : Fin n, ((n - 1).choose t.val) ^ (m t) : ℕ) : ℚ) := by
  classical
  intro N M
  have hN : N.permanent =
      ∑ r : Fin n → Fin n,
        ((-2 : ℚ) ^ (∑ i : Fin n, (r i).val) /
          ((∏ i : Fin n, (n - 1).choose (r i).val : ℕ) : ℚ)) *
        ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) *
        ((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r i).val : ℕ) : ℚ) := by
    unfold Matrix.permanent N
    simp only [Matrix.of_apply]
    simp_rw [krawtchouk_div_choose]
    simp_rw [Fintype.prod_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, (-2 : ℚ) ^ (r i).val *
          (((σ i).val.choose (r i).val : ℚ) * (i.val.choose (r i).val : ℚ)) /
          ((n - 1).choose (r i).val : ℚ)) =
        ((-2 : ℚ) ^ (∑ i : Fin n, (r i).val) /
          ((∏ i : Fin n, (n - 1).choose (r i).val : ℕ) : ℚ)) *
        ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) *
        ((∏ i : Fin n, (σ i).val.choose (r i).val : ℕ) : ℚ) := by
      intro σ
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hN]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := M) (g := mult)
    (fun r _ => Finset.mem_image_of_mem mult (Finset.mem_univ r))]
  apply Finset.sum_congr rfl
  intro m hm
  have hinner : ∀ r ∈ Finset.univ.filter (fun r : Fin n → Fin n => mult r = m),
      ((-2 : ℚ) ^ (∑ i : Fin n, (r i).val) /
        ((∏ i : Fin n, (n - 1).choose (r i).val : ℕ) : ℚ)) *
      ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) *
      ((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (σ i).val.choose (r i).val : ℕ) : ℚ) =
      ((-2 : ℚ) ^ (∑ t : Fin n, t.val * m t) *
        ((∏ t : Fin n, (m t).factorial : ℕ) : ℚ) *
        ((fiberSum m : ℕ) : ℚ) /
        ((∏ t : Fin n, ((n - 1).choose t.val) ^ (m t) : ℕ) : ℚ)) *
      ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ) := by
    intro r hr
    have hmr : mult r = m := (Finset.mem_filter.mp hr).2
    rw [sum_over_fiber_eq r, prod_over_fiber_eq (fun t : Fin n => (n - 1).choose t.val) r,
      perm_choose_eq_fact_mul_fiberSum r, hmr]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hfs : ((∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin n => mult r = m),
      ((∏ i : Fin n, i.val.choose (r i).val : ℕ) : ℚ))) = ((fiberSum m : ℕ) : ℚ) := by
    unfold fiberSum
    push_cast
    rfl
  rw [hfs]
  ring

lemma bits_subadd (a b : ℕ) : s2 (a+b) ≤ s2 a + s2 b := by
  have := padicValNat_choose_eq_s2 (N:=a+b) (k:=a) (by omega)
  rw [Nat.add_sub_cancel_left] at this
  omega

lemma pack_bits (u r x : ℕ) (h : x < 2^r) : s2 (x+2^r*u) = s2 x+s2 u := by
  induction r generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this,s2_zero]
  | succ n ih =>
    have h' : x/2 < 2^n := by rw [pow_succ] at h; omega
    rw [pow_succ,mul_comm (2^n),mul_assoc, s2_step (x+_), s2_step x,
      show (x+2*(2^n*u))/2=x/2+2^n*u by omega,
      show (x+2*(2^n*u))%2=x%2 by omega,ih _ h']
    omega

def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => binom n k * (n-k) / (k+1)

lemma binom_eq (n k : ℕ) : binom n k = Nat.choose n k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def valuation (x : ℕ) := (x ^^^ (x-1)).log2

lemma val_ok (x : ℕ) : valuation x = padicValNat 2 x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x; simp [valuation]
    have hn : x ^^^ (x-1) ≠ 0 := mt Nat.xor_eq_zero_iff.mp (by omega)
    unfold valuation
    by_cases hd : 2 ∣ x
    · have hv := congrArg (padicValNat 2) (Nat.div_mul_cancel hd)
      rw [padicValNat.mul (by omega) (by decide),padicValNat_self] at hv
      have hi := ih (x/2) (by omega)
      rw [valuation,Nat.log2_eq_iff (mt Nat.xor_eq_zero_iff.mp (by omega))] at hi
      have ht : (x ^^^ (x-1))/2 = x/2 ^^^ (x/2-1) := by
        rw [Nat.xor_div_two,show (x-1)/2=x/2-1 by omega]
      rw [Nat.log2_eq_iff hn,← hv,pow_succ 2 (padicValNat 2 (x/2)),
        pow_succ 2 (padicValNat 2 (x/2)+1)]
      omega
    · have he : (x ^^^ (x-1))/2 = 0 := by
        rw [Nat.xor_div_two,show (x-1)/2=x/2 by omega,Nat.xor_self]
      rw [padicValNat.eq_zero_of_not_dvd hd,Nat.log2_eq_iff hn]
      omega

def lookup (i : ℕ) : ℕ := (0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*i)) % 16

def popLoop : ℕ → ℕ → ℕ
  | 0,_ => 0
  | f+1,x => if x < 512 then lookup x else lookup (x%512) + popLoop f (x/512)

def pop (x : ℕ) := popLoop (x.log2/9+1) x

lemma lookup_ok (x : ℕ) (h : x < 512) : lookup x = s2 x := by
  let g (k : ℕ) := k%2 + k/2%2 + k/4%2 + k/8%2 + k/16%2 +
    k/32%2 + k/64%2 + k/128%2 + k/256%2
  have ha : ∀ x : Fin 512, lookup x = g x := by unfold g; decide +kernel
  rw [ha ⟨x,h⟩]
  change g x = s2 x
  have hf (x : ℕ) (hx : x < 2) : s2 x = x := by
    rw [s2_step,Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx,s2_zero,zero_add]
  rw [s2_step,s2_step,s2_step,s2_step,s2_step,s2_step,s2_step,s2_step,hf _ (by omega)]
  dsimp [g]
  omega

lemma popLoop_ok (f x : ℕ) (hx : x < 2^(9*f)) : popLoop f x = s2 x := by
  induction f generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [popLoop,this,s2_zero]
  | succ f ih =>
    rw [mul_add,mul_one,pow_add] at hx
    rw [popLoop]
    split
    · exact lookup_ok _ ‹_›
    · rw [lookup_ok _ (by omega),ih _ (by omega),
        ←pack_bits (x/512) 9 (x%512) (by omega)]
      exact congrArg s2 (Nat.mod_add_div x 512)

lemma pop_ok (x : ℕ) : pop x = s2 x := by
  apply popLoop_ok
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by decide) x).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

abbrev Key := ℕ × ℤ
abbrev Series := AddMonoidAlgebra ℕ Key
abbrev Atom := Key × ℕ
noncomputable abbrev atom (k : Key) (c : ℕ) : Series := AddMonoidAlgebra.single k c

def grade (x : Key) (c : ℕ) : ℤ := x.2 + 2*(padicValNat 2 c : ℤ) - s2 x.1
def price (x : Atom) : ℤ := x.1.2 + 2*(valuation x.2 : ℤ) - pop x.1.1
lemma price_ok (x : Atom) : price x = grade x.1 x.2 := by simp [price,grade,pop_ok,val_ok]

inductive High (h : ℤ) : Series → Prop
  | nil : High h 0
  | term (x : Key) (c : ℕ) (hc : h ≤ grade x c) : High h (atom x c)
  | plus {A B : Series} : High h A → High h B → High h (A+B)

lemma High.lower {A : Series} {a b : ℤ} (h : High a A) (hl : b ≤ a) : High b A := by
  induction h with
  | nil => exact .nil
  | term x c hc => exact .term x c (hl.trans hc)
  | plus _ _ i j => exact .plus i j

lemma High.mul {A B : Series} {a b : ℤ} (h : High a A) (g : High b B) :
    High (a+b) (A*B) := by
  induction h with
  | nil => rw [zero_mul]; exact .nil
  | plus _ _ i j => rw [add_mul]; exact .plus i j
  | term x c hc =>
    induction g with
    | nil => rw [mul_zero]; exact .nil
    | plus _ _ i j => rw [mul_add]; exact .plus i j
    | term y d hd =>
      by_cases hz : c=0 ∨ d=0
      · rcases hz with rfl|rfl <;> simp [atom] <;> exact .nil
      rw [atom,atom,AddMonoidAlgebra.single_mul_single]
      apply High.term
      simp only [grade,Prod.fst_add,Prod.snd_add,padicValNat.mul (show c ≠ 0 by tauto)
        (show d ≠ 0 by tauto)] at *
      have := bits_subadd x.1 y.1
      omega

lemma High.val {A : Series} {a : ℤ} (h : High a A) (x : Key) (hx : A.coeff x ≠ 0) :
    a ≤ grade x (A.coeff x) := by
  induction h with
  | nil => simp at hx
  | term y c hc =>
    by_cases hxy : x = y
    · subst x; simpa [atom]
    · simp [atom,hxy] at hx
  | @plus P Q _ _ i j =>
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at hx ⊢
    by_cases hp : P.coeff x = 0
    · rw [hp,zero_add] at hx ⊢
      exact j hx
    by_cases hq : Q.coeff x = 0
    · rw [hq,add_zero] at hx ⊢
      exact i hx
    let e := min (padicValNat 2 (P.coeff x)) (padicValNat 2 (Q.coeff x))
    have hm : e ≤ padicValNat 2 (P.coeff x + Q.coeff x) :=
      (padicValNat_dvd_iff_le hx).mp (dvd_add
        ((padicValNat_dvd_iff_le hp).mpr (min_le_left _ _))
        ((padicValNat_dvd_iff_le hq).mpr (min_le_right _ _)))
    specialize i hp
    specialize j hq
    unfold grade at *
    unfold e at hm
    omega

noncomputable def value (L : List Atom) : Series := (L.map fun x => atom x.1 x.2).sum

lemma value_cons (x : Atom) (L : List Atom) :
    value (x::L) = atom x.1 x.2 + value L := by simp [value]

def cut (h : ℤ) (L : List Atom) :=
  L.filter fun x => x.2 != 0 && decide (price x ≤ h)

def Near (h : ℤ) (P : Series) (L : List Atom) :=
  ∃ R, P = value L + R ∧ High (h+1) R

lemma cut_ok (h : ℤ) (L : List Atom) : Near h (value L) (cut h L) := by
  induction L with
  | nil => exact ⟨0,by simp [value,cut],.nil⟩
  | cons x L ih =>
    obtain ⟨R,he,hr⟩ := ih
    by_cases hz : x.2 = 0
    · refine ⟨R,?_,hr⟩
      rw [value_cons,he,hz]
      simp [cut,hz,atom]
    by_cases hp : price x ≤ h
    · refine ⟨R,?_,hr⟩
      rw [value_cons,he]
      simp [cut,hz,hp,value_cons,add_assoc]
    · refine ⟨atom x.1 x.2+R,?_,.plus (.term _ _ ?_) hr⟩
      · rw [value_cons,he]
        simp [cut,hp,add_left_comm]
      · rw [price_ok] at hp
        omega

def combine (x : Atom) : List Atom → List Atom
  | [] => [x]
  | y::L => if x.1 = y.1 then (x.1,x.2+y.2)::L else x::y::L

def compact (L : List Atom) :=
  (L.insertionSort (fun x y => x.1.1 ≤ y.1.1)).foldr combine []

lemma value_combine (x : Atom) (L : List Atom) :
    value (combine x L) = atom x.1 x.2 + value L := by
  cases L with
  | nil => rfl
  | cons y L =>
    rw [combine]
    split
    · next e =>
      simp only [value_cons,e,atom,AddMonoidAlgebra.single_add,add_assoc]
    · rw [value_cons]

lemma value_compact (L : List Atom) : value (compact L) = value L := by
  have h (K : List Atom) : value (K.foldr combine []) = value K := by
    induction K with
    | nil => rfl
    | cons x K ih => rw [List.foldr_cons,value_combine,ih,value_cons]
  rw [compact,h]
  exact ((List.perm_insertionSort (fun x y : Atom => x.1.1 ≤ y.1.1) L).map (fun x : Atom => atom x.1 x.2)).sum_eq

def cross (L M : List Atom) := L.flatMap fun x => M.map fun y =>
  (x.1+y.1,x.2*y.2)

lemma value_cross (L M : List Atom) : value (cross L M) = value L * value M := by
  induction L with
  | nil => simp [value,cross]
  | cons x L ih =>
    have h (K : List Atom) :
        value (K.map fun y => (x.1+y.1,x.2*y.2)) = atom x.1 x.2 * value K := by
      induction K with
      | nil => simp [value]
      | cons y K ik =>
        rw [List.map_cons,value_cons,ik,value_cons,mul_add]
        rw [atom,atom,atom,AddMonoidAlgebra.single_mul_single]
    have app (K L : List Atom) : value (K ++ L) = value K + value L := by
      simp [value,List.sum_append]
    rw [value_cons,add_mul,←ih]
    unfold cross
    rw [List.flatMap_cons,app,h]

def join (h : ℤ) (L M : List Atom) :=
  cut h (compact (cut h (cross L M)))

lemma Near.more {h : ℤ} {P Q : Series} {L : List Atom} (hn : Near h P L)
    (hq : High (h+1) Q) : Near h (P+Q) L := by
  obtain ⟨R,he,hr⟩ := hn
  exact ⟨R+Q,by rw [he,add_assoc],.plus hr hq⟩

lemma join_ok (h : ℤ) (L M : List Atom) :
    Near h (value L * value M) (join h L M) := by
  obtain ⟨R,he,hr⟩ := cut_ok h (cross L M)
  rw [value_cross] at he
  rw [he,join]
  apply Near.more _ hr
  have hh := cut_ok h (compact (cut h (cross L M)))
  rw [value_compact] at hh
  exact hh

def enough (b : ℤ) (L : List Atom) := L.all fun x => decide (b ≤ price x)

lemma enough_ok {b : ℤ} {L : List Atom} (h : enough b L = true) :
    High b (value L) := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    simp only [enough,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,price_ok] at h
    rw [value_cons]
    exact .plus (.term _ _ h.1) (ih (by simpa only [enough,price_ok] using h.2))

lemma pair_ok {a b h : ℤ} {P Q : Series} {L M : List Atom}
    (ha : a+b ≤ h) (hp : Near (h-b) P L) (hq : Near (h-a) Q M)
    (hl : enough a L = true) (hm : enough b M = true) :
    Near h (P*Q) (join h L M) := by
  obtain ⟨U,hp',hu⟩ := hp
  obtain ⟨V,hq',hv⟩ := hq
  rw [hp',hq',add_mul,mul_add]
  apply Near.more
  · exact Near.more (join_ok h L M) (((enough_ok hl).mul hv).lower (by omega))
  · exact (hu.mul (.plus (enough_ok hm) (hv.lower (by omega)))).lower (by omega)

def label (n k : ℕ) : Key :=
  (2^(9*k), (k:ℤ) - (valuation (binom (n-1) k) : ℤ))

def entry (n i k : ℕ) : Atom := (label n k,binom i k)

noncomputable def line (n i : ℕ) : Series :=
  ∑ k ∈ range n, atom (label n k) (binom i k)

def rowList (n i : ℕ) := (List.range 15).map (entry n i)

def labels (n : ℕ) := (List.range 28).all fun k =>
  decide (k < 15 ∨ 9 + valuation (binom (n-1) k) ≤ k)

lemma label_grade (n i k : ℕ) (hc : labels n = true) (hn : n ≤ 304) (hk : 15 ≤ k) (hu : k < n) :
    8 ≤ grade (label n k) (binom i k) := by
  have h := padicValNat_choose_eq_s2 (N:=n-1) (k:=k) (by omega)
  have hl := s2_le_of_lt_pow (k:=9) (x:=k) (by omega)
  have hr := s2_le_of_lt_pow (k:=9) (x:=n-1-k) (by omega)
  have hb : s2 (2^(9*k)) = 1 := by
    simpa [s2_zero,s2_one] using pack_bits 1 (9*k) 0 (by positivity)
  simp only [grade,label,val_ok,binom_eq,hb]
  by_cases hlt : k < 28
  · have hh := List.all_eq_true.mp hc k (List.mem_range.mpr hlt)
    simp only [decide_eq_true_eq,val_ok,binom_eq] at hh
    omega
  omega

lemma line_ok (n i : ℕ) (h : ℤ) (hc : labels n = true) (hn : 15 ≤ n) (hu : n ≤ 304) (hh : h ≤ 7) :
    Near h (line n i) (cut h (rowList n i)) := by
  have hd (m : ℕ) (hm : 15 ≤ m) (hl : m ≤ n) :
      Near h (∑ k ∈ range m, atom (label n k) (binom i k)) (cut h (rowList n i)) := by
    induction m,hm using Nat.le_induction with
    | base =>
      have ht : value (rowList n i) = ∑ k ∈ range 15, atom (label n k) (binom i k) := by
        rw [value,rowList,List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
        rfl
      rw [← ht]
      exact cut_ok _ _
    | succ m hm ih =>
      rw [sum_range_succ]
      exact Near.more (ih (by omega)) (.term _ _ (le_trans (by omega : h+1 ≤ 8)
        (label_grade n i m hc hu hm hl)))
  exact hd n hn le_rfl

inductive Tree
  | tip (lo : ℤ) (i : ℕ)
  | fork (lo : ℤ) (l r : Tree)

def Tree.bound : Tree → ℤ
  | .tip b _ => b
  | .fork b _ _ => b

def Tree.rows : Tree → List ℕ
  | .tip _ i => [i]
  | .fork _ l r => l.rows ++ r.rows

noncomputable def Tree.product (n : ℕ) (T : Tree) : Series := (T.rows.map (line n)).prod

def checkList (b : ℤ) (ok : Bool) (L : List Atom) := (ok && enough b L,L)

def run (n : ℕ) : Tree → ℤ → Bool × List Atom
  | .tip b i,h => checkList b (decide (h ≤ 7)) (cut h (rowList n i))
  | .fork b l r,h =>
    let U := run n l (h-r.bound)
    let V := run n r (h-l.bound)
    checkList b (U.1 && V.1 && decide (l.bound + r.bound ≤ h)) (join h U.2 V.2)

lemma run_ok (n : ℕ) (hc : labels n = true) (hn : 15 ≤ n) (hu : n ≤ 304) (T : Tree) (h : ℤ)
    (ho : (run n T h).1 = true) :
    Near h (T.product n) (run n T h).2 ∧ enough T.bound (run n T h).2 = true := by
  induction T generalizing h with
  | tip b i =>
    simp only [run,checkList,Bool.and_eq_true,decide_eq_true_eq,Tree.product,Tree.rows,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Tree.bound] at ho ⊢
    exact ⟨line_ok n i h hc hn hu ho.1,ho.2⟩
  | fork b l r il ir =>
    rw [run,checkList] at ho
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ho
    obtain ⟨hl,ha⟩ := il (h-r.bound) ho.1.1.1
    obtain ⟨hr,hb⟩ := ir (h-l.bound) ho.1.1.2
    rw [run,checkList,Tree.bound]
    refine ⟨?_,ho.2⟩
    rw [Tree.product,Tree.rows,List.map_append,List.prod_append]
    exact pair_ok ho.1.2 hl hr ha hb

noncomputable def board (n : ℕ) : Series := ∏ i ∈ range n, line n i

def winner (h : ℤ) : List Atom → Bool
  | [x] => x.2 != 0 && decide (price x = h)
  | _ => false

def test (n : ℕ) (T : Tree) : Bool :=
  let R := run n T T.bound
  (labels n && decide (15 ≤ n ∧ n ≤ 304)) &&
    (T.rows.insertionSort (· ≤ ·) == List.range n) &&
    R.1 && winner T.bound R.2

def SingleLow (P : Series) :=
  ∃ (k : Key), P.coeff k ≠ 0 ∧ ∀ k' : Key, k' ≠ k → P.coeff k' ≠ 0 →
    grade k (P.coeff k) < grade k' (P.coeff k')

lemma strict_add (x y : ℕ) (hx : x ≠ 0) (hxy : padicValNat 2 x < padicValNat 2 y) :
    padicValNat 2 (x+y) ≤ padicValNat 2 x := by
  by_contra! hh
  have hd := (padicValNat_dvd_iff_le (p:=2) (a:=x+y) (by omega)).mpr hh
  have hy : y ≠ 0 := by intro e; simp [e] at hxy
  have he := (padicValNat_dvd_iff_le (p:=2) hy).mpr hxy
  have ha := (padicValNat_dvd_iff_le (p:=2) hx).mp ((Nat.dvd_add_iff_left he).mpr hd)
  omega

lemma one_ok {L : List Atom} {P : Series} {h : ℤ}
    (hn : Near h P L) (hw : winner h L = true) : SingleLow P := by
  match L with
  | [] => simp [winner] at hw
  | _::_::_ => simp [winner] at hw
  | [x] =>
    simp only [winner,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,price_ok] at hw
    obtain ⟨R,he,hr⟩ := hn
    rw [he]
    have hx : grade x.1 (x.2 + R.coeff x.1) ≤ h := by
      by_cases hz : R.coeff x.1 = 0
      · rw [hz,add_zero,hw.2]
      have hh := hr.val x.1 hz
      obtain ⟨hc,hd⟩ := hw
      unfold grade at *
      have := strict_add _ _ hc (by omega : padicValNat 2 x.2 < padicValNat 2 (R.coeff x.1))
      omega
    refine ⟨x.1,?_,?_⟩
    · simp [value,atom,hw.1]
    · intro k hk hne
      simp [value,atom,hk] at hne ⊢
      exact lt_of_le_of_lt hx (lt_of_lt_of_le (by omega : h < h+1) (hr.val _ hne))

lemma test_ok (n : ℕ) (T : Tree) (ht : test n T = true) : SingleLow (board n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨hc,hn,hu⟩,eq⟩,ok⟩,win⟩ := ht
  have he : T.product n = board n := by
    have hp := List.perm_insertionSort (· ≤ ·) T.rows
    rw [eq] at hp
    rw [Tree.product,←(hp.map (line n)).prod_eq,
      ← List.prod_toFinset _ List.nodup_range,List.toFinset_range]
    rfl
  rw [←he]
  exact one_ok (run_ok n hc hn hu T T.bound ok).1 win

def block (c : ℤ) : ℕ → ℕ → Tree
  | 0,u => .tip (c-1) (u%512)
  | d+1,u => .fork (c*2^(d+1)-1) (block c d u) (block c d (u >>> (9*2^d)))

def glue (l r : Tree) := Tree.fork (l.bound+r.bound) l r

def code {n : ℕ} (m : Fin n → ℕ) := ∑ t : Fin n, m t * 2^(9*t.val)

def tag {n : ℕ} (m : Fin n → ℕ) : Key :=
  (code m, ∑ t : Fin n, (m t : ℤ) * ((t.val:ℤ) - (padicValNat 2 ((n-1).choose t.val) : ℤ)))

lemma pack_succ {n : ℕ} (m : Fin (n+1) → ℕ) :
    code m = m 0 + 512 * code (fun j : Fin n => m j.succ) := by
  rw [code,Fin.sum_univ_succ,code,mul_sum]
  simp only [Fin.val_zero,mul_zero,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [Fin.val_succ,mul_add,mul_one,pow_add]
  norm_num
  ring

lemma code_inj {n : ℕ} (m m' : Fin n → ℕ) (hm : ∀ i, m i < 512)
    (hm' : ∀ i, m' i < 512) (he : code m = code m') : m = m' := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [pack_succ,pack_succ] at he
    have h1 := hm 0
    have h2 := hm' 0
    have hh := ih (fun j => m j.succ) (fun j => m' j.succ)
      (fun j => hm _) (fun j => hm' _) (by omega)
    funext i
    refine Fin.cases ?_ (fun j => congrFun hh j) i
    omega

lemma code_bits {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, m i < 512) :
    s2 (code m) = ∑ i, s2 (m i) := by
  induction n with
  | zero => simp [code,s2_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ,pack_succ,show 512=2^9 by decide,pack_bits _ _ _ (hm 0)]
    exact congrArg (s2 (m 0) + ·) (ih _ (fun i => hm _))

lemma tag_mult {n : ℕ} (r : Fin n → Fin n) :
    ∑ i, label n (r i).val = tag (mult r) := by
  have hf {M : Type} [AddCommMonoid M] (f : Fin n → M) :
      ∑ i, f (r i) = ∑ k, mult r k • f k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=r) (fun _ _ => mem_univ _)]
    refine sum_congr rfl ?_
    intro k _
    calc
      _ = ∑ _i ∈ univ.filter (fun i => r i = k), f k :=
        sum_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2)
      _ = _ := by rw [sum_const]; rfl
  rw [hf (fun i => label n i.val)]
  ext <;> simp [tag,code,Prod.fst_sum,Prod.snd_sum,label,binom_eq,val_ok]

lemma mult_lt {n : ℕ} (hn : n ≤ 304) (r : Fin n → Fin n) (t : Fin n) : mult r t < 512 := by
  have h := single_le_sum (f:=mult r) (fun _ _ => Nat.zero_le _) (mem_univ t)
  rw [sum_mult] at h
  omega

lemma tag_inj {n : ℕ} (hn : n ≤ 304) {r s : Fin n → Fin n} :
    tag (mult r) = tag (mult s) ↔ mult r = mult s :=
  ⟨fun e => code_inj _ _ (mult_lt hn r) (mult_lt hn s) (congrArg Prod.fst e),congrArg tag⟩

lemma board_expand (n : ℕ) :
    board n = ∑ r : Fin n → Fin n, atom (tag (mult r)) (∏ i : Fin n, i.val.choose (r i).val) := by
  rw [board,Finset.prod_range]
  have hf (i : Fin n) : line n i.val =
      ∑ t : Fin n, atom (label n t.val) (i.val.choose t.val) := by
    simp only [line,Finset.sum_range,binom_eq]
  simp_rw [hf,Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  simp only [atom,AddMonoidAlgebra.prod_single,tag_mult]

lemma board_coeff {n : ℕ} (x : Key) :
    (board n).coeff x = ∑ r ∈ univ.filter (fun r : Fin n → Fin n => tag (mult r) = x),
      ∏ i : Fin n, i.val.choose (r i).val := by
  rw [board_expand,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,sum_filter]
  apply sum_congr rfl
  intro i _
  simp [atom,Finsupp.single_apply,eq_comm]

lemma board_fiber {n : ℕ} (hn : n ≤ 304) (r : Fin n → Fin n) :
    (board n).coeff (tag (mult r)) = fiberSum (mult r) := by
  rw [board_coeff,fiberSum]
  simp only [tag_inj hn]

lemma board_min {n : ℕ} (hn : n ≤ 304) (h : SingleLow (board n)) :
    ∃ m ∈ univ.image (@mult n), fiberSum m ≠ 0 ∧
    ∀ l ∈ univ.image (@mult n), l ≠ m → fiberSum l ≠ 0 →
      grade (tag m) (fiberSum m) < grade (tag l) (fiberSum l) := by
  obtain ⟨k,hk,hmin⟩ := h
  obtain ⟨r,hr⟩ : ∃ r : Fin n → Fin n, tag (mult r) = k := by
    by_contra! hno
    apply hk
    rw [board_coeff]
    simp [hno]
  subst k
  rw [board_fiber hn] at hk hmin
  refine ⟨mult r,mem_image_of_mem mult (mem_univ r),hk,?_⟩
  intro l hl hne hz
  obtain ⟨s,_,rfl⟩ := mem_image.mp hl
  have := hmin (tag (mult s)) (mt (tag_inj hn).mp hne)
  rw [board_fiber hn] at this
  exact this hz

lemma factBits {n : ℕ} {m : Fin n → ℕ} (ht : ∑ i, m i = n) :
    (∑ i, padicValNat 2 (m i).factorial) + (∑ i, s2 (m i)) = n := by
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl ?_) ht
  intro i _
  have := padicValNat_factorial_le 2 (m i)
  unfold s2
  omega

lemma grade_tag {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i < 512) (c : ℕ) :
    grade (tag m) c =
      ((∑ k, k.val * m k : ℕ) : ℤ) - ((∑ k, m k * padicValNat 2 ((n-1).choose k.val) : ℕ) : ℤ)
      + 2 * (padicValNat 2 c : ℤ) - ((∑ k, s2 (m k) : ℕ) : ℤ) := by
  rw [grade,tag]
  simp only [code_bits m hm, Nat.cast_sum,Nat.cast_mul,mul_sub,sum_sub_distrib]
  congr 3
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- Use the normalized Krawtchouk partition formula and clear denominators as
in the companion proof. The minimizing term can now be an arbitrary fiber. -/
private lemma conclude (n : ℕ) (hn : n ≤ 304) (h : SingleLow (board n)) :
    (krawtchouk n).permanent ≠ 0 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => (krawtchouk n i j : ℚ) / ((n - 1).choose i.val : ℚ)
  have hNrel : (∏ i : Fin n, ((n - 1).choose i.val : ℚ)) * N.permanent =
      ((krawtchouk n).permanent : ℚ) := by
    rw [← permanent_scale_rows_rat N (fun i => ((n - 1).choose i.val : ℚ))]
    have hmat : (Matrix.of fun i j => ((n - 1).choose i.val : ℚ) * N i j) =
        Matrix.of fun i j => (krawtchouk n i j : ℚ) := by
      ext i j
      have hci : ((n - 1).choose i.val : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show i.val ≤ n - 1 by omega)).ne'
      simp [N, mul_div_cancel₀ _ hci]
    rw [hmat]
    unfold Matrix.permanent
    simp
  suffices hNne : N.permanent ≠ 0 by
    intro hzero
    rw [hzero, Int.cast_zero] at hNrel
    have hprod_ne : (∏ i : Fin n, ((n - 1).choose i.val : ℚ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (Nat.choose_pos (show i.val ≤ n - 1 by omega)).ne'
    exact (mul_ne_zero hprod_ne hNne) hNrel
  let D : ℕ := ∏ t : Fin n, ((n - 1).choose t.val) ^ n
  have hDpos : 0 < D := Finset.prod_pos fun t _ => pow_pos (Nat.choose_pos (by omega)) n
  have hDne : D ≠ 0 := hDpos.ne'
  let M : Finset (Fin n → ℕ) := Finset.univ.image mult
  let den (m : Fin n → ℕ) : ℕ := ∏ t : Fin n, ((n - 1).choose t.val) ^ (m t)
  have hden_pos (m : Fin n → ℕ) : 0 < den m :=
    Finset.prod_pos fun t _ => pow_pos (Nat.choose_pos (by omega)) (m t)
  have hden_dvd (m : Fin n → ℕ) (hm : m ∈ M) : den m ∣ D := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm
    apply Finset.prod_dvd_prod_of_dvd
    intro t _
    have hle : mult r t ≤ n := by
      have h := Finset.single_le_sum (f := fun x : Fin n => mult r x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [sum_mult] at h
      exact h
    exact pow_dvd_pow _ hle
  let T (m : Fin n → ℕ) : ℤ :=
    (-2 : ℤ) ^ (∑ t : Fin n, t.val * m t) *
      ((∏ t : Fin n, (m t).factorial : ℕ) : ℤ) *
      ((fiberSum m : ℕ) : ℤ) ^ 2 *
      ((D / den m : ℕ) : ℤ)
  have hDN : (D : ℚ) * N.permanent = ((∑ m ∈ M, T m : ℤ) : ℚ) := by
    rw [normalized_permanent_partition_formula n, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    have hdne : (den m : ℚ) ≠ 0 := by exact_mod_cast (hden_pos m).ne'
    have hden_cast : (∏ x : Fin n, ((n - 1).choose x.val : ℚ) ^ m x) = (den m : ℚ) := by
      simp [den]
    have hdiv : (((D / den m : ℕ) : ℤ) : ℚ) = (D : ℚ) / (den m : ℚ) := by
      rw [Int.cast_natCast, eq_div_iff hdne]
      exact_mod_cast Nat.div_mul_cancel (hden_dvd m hm)
    dsimp only [T]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, hdiv]
    push_cast
    rw [hden_cast]
    ring
  suffices hsum_ne : (∑ m ∈ M, T m) ≠ 0 by
    intro h0
    rw [h0, mul_zero] at hDN
    have : ((∑ m ∈ M, T m : ℤ) : ℚ) = 0 := hDN.symm
    exact hsum_ne (by exact_mod_cast this)
  obtain ⟨m₀,hm₀_mem,h₀,hstrict⟩ := board_min hn h
  let V := padicValNat 2 (T m₀).natAbs
  have hv (m : Fin n → ℕ) (hmem : m ∈ M) (hA0 : fiberSum m ≠ 0) :
      (T m).natAbs ≠ 0 ∧
      (padicValNat 2 (T m).natAbs : ℤ) = n + (padicValNat 2 D : ℤ) + grade (tag m) (fiberSum m) := by
    have hT : (T m).natAbs = 2 ^ (∑ t : Fin n, t.val * m t) *
        (∏ t : Fin n, (m t).factorial) * (fiberSum m) ^ 2 * (D / den m) := by
      simp only [T,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      rfl
    rw [hT]
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmem
    set m := mult r
    have hsum_m : ∑ t : Fin n, m t = n := sum_mult r
    have hQpos : 0 < D / den m :=
      Nat.div_pos (Nat.le_of_dvd hDpos (hden_dvd m hmem)) (hden_pos m)
    have hprod_fact_ne : (∏ t : Fin n, (m t).factorial) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => Nat.factorial_ne_zero (m t)
    have hpos_prod :
        2 ^ (∑ t : Fin n, t.val * m t) * (∏ t : Fin n, (m t).factorial) *
          (fiberSum m) ^ 2 * (D / den m) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hprod_fact_ne)
        (pow_ne_zero 2 hA0)) hQpos.ne'
    have hvQ : padicValNat 2 (D / den m) + padicValNat 2 (den m) = padicValNat 2 D := by
      have h := congrArg (padicValNat 2) (Nat.div_mul_cancel (hden_dvd m hmem))
      rwa [padicValNat.mul hQpos.ne' (hden_pos m).ne'] at h
    have hvLHS : padicValNat 2 (2 ^ (∑ t : Fin n, t.val * m t) *
          (∏ t : Fin n, (m t).factorial) * (fiberSum m) ^ 2 * (D / den m)) =
        (∑ t : Fin n, t.val * m t) + (∑ t : Fin n, padicValNat 2 (m t).factorial) +
          2 * padicValNat 2 (fiberSum m) + padicValNat 2 (D / den m) := by
      rw [padicValNat.mul (mul_ne_zero (mul_ne_zero (by positivity) hprod_fact_ne)
          (pow_ne_zero 2 hA0)) hQpos.ne',
        padicValNat.mul (mul_ne_zero (by positivity) hprod_fact_ne) (pow_ne_zero 2 hA0),
        padicValNat.mul (by positivity) hprod_fact_ne,
        padicValNat.prime_pow, padicValNat.pow,
        padicValNat_prod _ _ (fun t _ => Nat.factorial_ne_zero (m t))]
    have hvden : padicValNat 2 (den m) =
        ∑ t : Fin n, m t * padicValNat 2 ((n - 1).choose t.val) := by
      unfold den
      rw [padicValNat_prod _ _ (fun t _ => pow_ne_zero _ (Nat.choose_pos (by omega)).ne')]
      apply Finset.sum_congr rfl
      intro t _
      rw [padicValNat.pow]
    rw [hvden] at hvQ
    refine ⟨hpos_prod,?_⟩
    rw [hvLHS, grade_tag (m:=m) (mult_lt hn r)]
    have := factBits hsum_m
    omega
  have hdvd (j : ℕ) (x : ℤ) : (2:ℤ)^j ∣ x ↔ (2:ℕ)^j ∣ x.natAbs := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
    rfl
  have hTm₀_not_dvd : ¬ ((2 : ℤ) ^ (V + 1) ∣ T m₀) := by
    rw [hdvd,padicValNat_dvd_iff_le (hv m₀ hm₀_mem h₀).1]
    exact Nat.not_succ_le_self V
  have hrest_dvd : ∀ m ∈ M.erase m₀, (2 : ℤ) ^ (V + 1) ∣ T m := by
    intro m hm
    have hne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    have hmem : m ∈ M := (Finset.mem_erase.mp hm).2
    by_cases hA0 : fiberSum m = 0
    · simp [T, hA0]
    rw [hdvd,padicValNat_dvd_iff_le (hv m hmem hA0).1]
    have hx := (hv m hmem hA0).2
    have hy := (hv m₀ hm₀_mem h₀).2
    have hz := hstrict m hmem hne hA0
    unfold V
    omega
  intro hsum0
  have hd_rest : (2 : ℤ) ^ (V + 1) ∣ ∑ m ∈ M.erase m₀, T m := Finset.dvd_sum hrest_dvd
  have hsplit : T m₀ + ∑ m ∈ M.erase m₀, T m = 0 := by
    rw [Finset.add_sum_erase M T hm₀_mem, hsum0]
  have hd_m0 : (2 : ℤ) ^ (V + 1) ∣ T m₀ := by
    have : T m₀ = -(∑ m ∈ M.erase m₀, T m) := by linarith
    rw [this]
    exact dvd_neg.mpr hd_rest
  exact hTm₀_not_dvd hd_m0

/-- Verify the two halves separately so the kernel can release their
intermediate tables before it checks the next multiplication. -/
def Recorded (n : ℕ) (T : Tree) (h : ℤ) (L : List Atom) := run n T h = (true,L)

lemma leafCert (n : ℕ) (T : Tree) (h : ℤ) (L : List Atom) (he : (run n T h == (true,L)) = true) :
    Recorded n T h L := beq_iff_eq.mp he

lemma combineCert {n : ℕ} {l r : Tree} {U V : List Atom} (b h : ℤ) (L : List Atom)
    {a c : ℤ} (hl : Recorded n l a U) (hr : Recorded n r c V)
    (hc : h-r.bound = a ∧ h-l.bound = c ∧ (checkList b (decide (l.bound + r.bound ≤ h)) (join h U V) == (true,L)) = true) :
    Recorded n (.fork b l r) h L := by
  unfold Recorded at *
  rw [run,hc.1,hc.2.1,hl,hr]
  exact beq_iff_eq.mp hc.2.2

lemma complete {n : ℕ} {T : Tree} {L : List Atom} (ht : Recorded n T T.bound L)
    (hh : (decide (15 ≤ n ∧ n ≤ 304) && labels n &&
      (T.rows.insertionSort (· ≤ ·) == List.range n) && winner T.bound L) = true) :
    SingleLow (board n) := by
  apply test_ok n T
  unfold Recorded at ht
  simp only [test,ht,Bool.and_eq_true] at hh ⊢
  exact ⟨⟨⟨⟨hh.1.1.2,hh.1.1.1⟩,hh.1.2⟩,trivial⟩,hh.2⟩
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma wins (n : ℕ) (hl : 4 < n) (hu : n ≤ 304) (h : n % 32 = 4) :
    SingleLow (board n) := by
  have he : n = 36 ∨ n = 68 ∨ n = 100 ∨ n = 132 ∨ n = 164 ∨ n = 196 ∨ n = 228 ∨ n = 260 ∨ n = 292 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact complete (combineCert (-2) (-2) [((0x24,0),1)]
      (leafCert 36 (block 0 5 0xf83c2e070d82c26030e8342a050c82422010f0382c060d02824020e03028040c0202000) (-1) [((0x20,0),1)] (by decide +kernel))
      (leafCert 36 (block 0 2 0x118844420) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-3) (-3) [((0x20000000024,0),10052340067912885290263463820973210481370248972514548166713107910601143804924770890573587421614007777005212272703088819980621337890625)]
      (combineCert (-2) (-2) [((0x20000000020,0),10052340067912885290263463820973210481370248972514548166713107910601143804924770890573587421614007777005212272703088819980621337890625)]
    (leafCert 68 (block 0 5 0x1f87c5e0f1b85c4e071e8745a0d1a8544a051f0785c0e1b0584c061e070580c1a0504804) (-1) [((0x20,0),1), ((0x20000000000,0),10052340067912885290263463820973210481370248972514548166713107910601143804924770890573587421614007777005212272703088819980621337890625)] (by decide +kernel))
    (leafCert 68 (block 0 5 0x1d86c560b1984c46031c86452091884442011d068540a1904844021c0605008180404000) (-1) [((0x20,0),1)] (by decide +kernel))
    (by decide +kernel))
      (leafCert 68 (block 0 2 0x219048440) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-3) (-3) [((0x64,0),1)]
      (combineCert (-2) (-2) [((0x60,0),1)]
    (combineCert (-1) (-1) [((0x40,0),1)]
      (leafCert 100 (block 0 5 0x1f0785c0e1b0584c061d068540a1904844021e070580c1a05048041c0605008180404000) 0 [((0x20,0),1)] (by decide +kernel))
      (leafCert 100 (block 0 5 0x1f87c5e0f1b85c4e071d86c560b1984c46031e8745a0d1a8544a051c8645209188444201) 0 [((0x20,0),1)] (by decide +kernel))
      (by decide +kernel))
    (leafCert 100 (block 0 5 0x2f93cae472d92ca6432e934aa452c924a2412f138ac462d128a4422e130a8442c120a040) (-1) [((0x20,0),1)] (by decide +kernel))
    (by decide +kernel))
      (leafCert 100 (block 0 2 0x31984c460) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-67) (-67) [((0x40000000044,-64),323690260548045466973329607102085139483815687263629779220050167328846733271262116701597245995773022755324438694068724403743761696504025522731953576727719388656408420188171517246334101923950864356577279960763399676860025711229559132953076900908174790375682324009856978375463597889910090799924195990020826807498366406434797681868076324462890625)]
      (combineCert (-66) (-66) [((0x40000000040,-64),323690260548045466973329607102085139483815687263629779220050167328846733271262116701597245995773022755324438694068724403743761696504025522731953576727719388656408420188171517246334101923950864356577279960763399676860025711229559132953076900908174790375682324009856978375463597889910090799924195990020826807498366406434797681868076324462890625)]
    (combineCert (-65) (-65) [((0x40000000000,-64),323690260548045466973329607102085139483815687263629779220050167328846733271262116701597245995773022755324438694068724403743761696504025522731953576727719388656408420188171517246334101923950864356577279960763399676860025711229559132953076900908174790375682324009856978375463597889910090799924195990020826807498366406434797681868076324462890625)]
      (leafCert 132 (block (-1) 5 0x3f0f8bc1e370b89c0e3b0d8ac16330988c063e0f0b81c360b0980c3a0d0a814320908804) (-32) [((0x20000000000,-32),42078166521842369152355246951529475204245148748078979113950177893216013212161372705777117656114789828519310766418209709933270544769825731363924787961877882480621337890625)] (by decide +kernel))
      (leafCert 132 (block (-1) 5 0x3f8fcbe1f378bc9e0f3b8dcae173389c8e073e8f4ba1d368b49a0d3a8d4aa15328948a05) (-32) [((0x20000000000,-32),7692594219380280846941167684385032249911930322914583970872411515234086228144920922328069976327569268123873285920301191430267260962114216055799348638975061476230621337890625)] (by decide +kernel))
      (by decide +kernel))
    (combineCert (-1) (-1) [((0x40,0),1)]
      (leafCert 132 (block 0 5 0x3d0e8b41a350a8940a390c8a4123108884023c0e0b018340a09008380c0a010300808000) 0 [((0x20,0),1)] (by decide +kernel))
      (leafCert 132 (block 0 5 0x3d8ecb61b358ac960b398cca6133188c86033c8e4b219348a49209388c4a211308848201) 0 [((0x20,0),1)] (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))
      (leafCert 132 (block 0 2 0x41a050480) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-3) (-3) [((0xa4,0),1)]
      (combineCert (-2) (-2) [((0xa0,0),1)]
    (combineCert (-1) (-1) [((0x80,0),1)]
      (combineCert (-1) 0 [((0x40,0),1)]
        (leafCert 164 (block 0 5 0x3e0f0b81c360b0980c3a0d0a8143209088043c0e0b018340a09008380c0a010300808000) 1 [((0x20,0),1)] (by decide +kernel))
        (leafCert 164 (block 0 5 0x3f0f8bc1e370b89c0e3b0d8ac16330988c063d0e8b41a350a8940a390c8a412310888402) 1 [((0x20,0),1)] (by decide +kernel))
        (by decide +kernel))
      (combineCert (-1) 0 [((0x40,0),1)]
        (leafCert 164 (block 0 5 0x3e8f4ba1d368b49a0d3a8d4aa15328948a053c8e4b219348a49209388c4a211308848201) 1 [((0x20,0),1)] (by decide +kernel))
        (leafCert 164 (block 0 5 0x3f8fcbe1f378bc9e0f3b8dcae173389c8e073d8ecb61b358ac960b398cca6133188c8603) 1 [((0x20,0),1)] (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (leafCert 164 (block 0 5 0x4fa3d2e874da2d26834ea352a854ca2522814f2392c864d22924824e23128844c2212080) (-1) [((0x20,0),1)] (by decide +kernel))
    (by decide +kernel))
      (leafCert 164 (block 0 2 0x51a8544a0) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-5) (-5) [((0x60000000064,0),1255448572037981245919022033794340524270559537634162553714274731765396199280151336791095566807050802043781095814354763513705151973860436087571696238640986717513466855909221967714388418030277351422733987153000756206026096681241332188272212786065903842431305833290593501584532955412931733554729637304251565618410853530052556580305897971003131547190825776948383461749117553639872740533695997171367586404714003772580888754186380874816184100024531697023536866988710700978989341756987261650242504054142330771380052394430209676071992425914030364932083561058107079588808119297027587890625)]
      (combineCert (-4) (-4) [((0x60000000060,0),1255448572037981245919022033794340524270559537634162553714274731765396199280151336791095566807050802043781095814354763513705151973860436087571696238640986717513466855909221967714388418030277351422733987153000756206026096681241332188272212786065903842431305833290593501584532955412931733554729637304251565618410853530052556580305897971003131547190825776948383461749117553639872740533695997171367586404714003772580888754186380874816184100024531697023536866988710700978989341756987261650242504054142330771380052394430209676071992425914030364932083561058107079588808119297027587890625)]
    (combineCert (-3) (-3) [((0x40000000060,0),323690260548045466973329607102085139483815687263629779220050167328846733271262116701597245995773022755324438694068724403743761696504025522731953576727719388656408420188171517246334101923950864356577279960763399676860025711229559132953076900908174790375682324009856978375463597889910090799924195990020826807498366406434797681868076324462890625), ((0x60000000040,0),1255448572037981245919022033794340524270559537634162553714274731765396199280151336791095566807050802043781095814354763513705151973860436087571696238640986717513466855909221967714388418030277351422733987153000756206026096681241332188272212786065903842431305833290593501584532955412931733554729637304251565618410853530052556580305897971003131547190825776948383461749117553639872740533695997171367586404714003772580888754186380874816184100024531697023536866988710700978989341756987261650242504054142330771380052394430209676071992425914030364932083561058107079588808119297027587890625)]
      (combineCert (-2) (-2) [((0x60,0),1), ((0x20000000040,0),3878549110227660194734657615886569895672818989034020591863001341989598654155023214338175985763756480372744091318715364369408350898582925326293549005541759363152365284349976195298203287185816084549134894440913134698545373976230621337890625), ((0x40000000020,0),323690260548045466973329607102085139483815687263629779220050167328846733271262116701597245995773022755324438694068724403743761696504025522731953576727719388656408420188171517246334101923950864356577279960763399676860025711229559132953076900908174790375682324009856978375463597889910090799924195990020826807498366406434797681868076324462890625), ((0x60000000000,0),1255448572037981245919022033794340524270559537634162553714274731765396199280151336791095566807050802043781095814354763513705151973860436087571696238640986717513466855909221967714388418030277351422733987153000756206026096681241332188272212786065903842431305833290593501584532955412931733554729637304251565618410853530052556580305897971003131547190825776948383461749117553639872740533695997171367586404714003772580888754186380874816184100024531697023536866988710700978989341756987261650242504054142330771380052394430209676071992425914030364932083561058107079588808119297027587890625)]
        (combineCert (-1) (-1) [((0x40,0),1), ((0x40000000000,0),323690260548045466973329607102085139483815687263629779220050167328846733271262116701597245995773022755324438694068724403743761696504025522731953576727719388656408420188171517246334101923950864356577279960763399676860025711229559132953076900908174790375682324009856978375463597889910090799924195990020826807498366406434797681868076324462890625)]
          (leafCert 196 (block 0 5 0x3f0f8bc1e370b89c0e3b0d8ac16330988c063e0f0b81c360b0980c3a0d0a814320908804) 0 [((0x20,0),1), ((0x10000000010,0),102499115576060507532281549134338770127413974446840628851611247880717928740539550781250), ((0x20000000000,0),42078166521842369152355246951529475204245148748078979113950177893216013212161372705777117656114789828519310766418209709933270544769825731363924787961877882480621337890625)] (by decide +kernel))
          (leafCert 196 (block 0 5 0x3f8fcbe1f378bc9e0f3b8dcae173389c8e073e8f4ba1d368b49a0d3a8d4aa15328948a05) 0 [((0x20,0),1), ((0x10000000010,0),900464455093183110588089828485732455373541877376060342295657189649224412490539550781250), ((0x20000000000,0),7692594219380280846941167684385032249911930322914583970872411515234086228144920922328069976327569268123873285920301191430267260962114216055799348638975061476230621337890625)] (by decide +kernel))
          (by decide +kernel))
        (leafCert 196 (block 0 5 0x5fa7d5e8f5ba5d4e875ea755a8d5aa554a855f2795c8e5b2594c865e271588c5a2514884) (-1) [((0x20,0),1), ((0x20000000000,0),3878549110227660194734657615886569895672818989034020591863001341989598654155023214338175985763756480372744091318715364369408350898582925326293549005541759363152365284349976195298203287185816084549134894440913134698545373976230621337890625)] (by decide +kernel))
        (by decide +kernel))
      (combineCert (-1) (-1) [((0x40,0),1)]
        (leafCert 196 (block 0 5 0x3d0e8b41a350a8940a390c8a4123108884023c0e0b018340a09008380c0a010300808000) 0 [((0x20,0),1)] (by decide +kernel))
        (leafCert 196 (block 0 5 0x3d8ecb61b358ac960b398cca6133188c86033c8e4b219348a49209388c4a211308848201) 0 [((0x20,0),1)] (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (leafCert 196 (block 0 5 0x5da6d568b59a4d46835ca65528958a4542815d269548a5924944825c2615088582414080) (-1) [((0x20,0),1)] (by decide +kernel))
    (by decide +kernel))
      (leafCert 196 (block 0 2 0x61b0584c0) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-4) (-4) [((0xe4,0),1)]
      (combineCert (-3) (-3) [((0xe0,0),1)]
    (combineCert (-2) (-2) [((0xc0,0),1)]
      (combineCert (-1) (-1) [((0x80,0),1)]
        (combineCert (-1) 0 [((0x40,0),1)]
          (leafCert 228 (block 0 5 0x3e0f0b81c360b0980c3a0d0a8143209088043c0e0b018340a09008380c0a010300808000) 1 [((0x20,0),1)] (by decide +kernel))
          (leafCert 228 (block 0 5 0x3f0f8bc1e370b89c0e3b0d8ac16330988c063d0e8b41a350a8940a390c8a412310888402) 1 [((0x20,0),1)] (by decide +kernel))
          (by decide +kernel))
        (combineCert (-1) 0 [((0x40,0),1)]
          (leafCert 228 (block 0 5 0x3e8f4ba1d368b49a0d3a8d4aa15328948a053c8e4b219348a49209388c4a211308848201) 1 [((0x20,0),1)] (by decide +kernel))
          (leafCert 228 (block 0 5 0x3f8fcbe1f378bc9e0f3b8dcae173389c8e073d8ecb61b358ac960b398cca6133188c8603) 1 [((0x20,0),1)] (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (combineCert (-1) (-1) [((0x40,0),1)]
        (leafCert 228 (block 0 5 0x5f2795c8e5b2594c865d269548a5924944825e271588c5a25148845c2615088582414080) 0 [((0x20,0),1)] (by decide +kernel))
        (leafCert 228 (block 0 5 0x5fa7d5e8f5ba5d4e875da6d568b59a4d46835ea755a8d5aa554a855ca65528958a454281) 0 [((0x20,0),1)] (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (leafCert 228 (block 0 5 0x6fb3daec76db2da6c36eb35aac56cb25a2c16f339acc66d329a4c26e331a8c46c321a0c0) (-1) [((0x20,0),1)] (by decide +kernel))
    (by decide +kernel))
      (leafCert 228 (block 0 2 0x71b85c4e0) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-260) (-260) [((0xc0000000044,-384),6162109301215726462435878966971824695435754432578003487163259563641812481973571147336085567278671140271150605415012910514125518014433562767212832876856282724989315238376933495150106900812623842329773712446785590389245040477321772956711116198714476737485679966091074528040686563751073304171465035335915396635870170608407235231727871323812044352132902453861857541393005381745076910467034564755161054247571303396889299292908314529468856086227498242839495471097033646079614375962386665148200249270671312961673210966353025071608648991878072507661561853702094796900286310749246940570861708723425992086520390836565038440606566352033389031445323840280818767521924786727672656158325089931482879078867227689756522900068673696033192613826145010106139289346321325525600234590519727633709992196491069212375650500222273411393302875230716204071095264764433075651941495324969447383228561993147928850949941443273175718478724596501920467942894221822085697878422277151614782244354135145252470150829425835232071099387961914898989198056125216753857023652360976623327650914670973187530004987195552687467276192583902991179063579445866078473785631064937925457760796414680018809328920781354099744930863380432128906250000000000000000000000000000000000000000000000000000000000000000)]
      (combineCert (-259) (-259) [((0xc0000000040,-384),6162109301215726462435878966971824695435754432578003487163259563641812481973571147336085567278671140271150605415012910514125518014433562767212832876856282724989315238376933495150106900812623842329773712446785590389245040477321772956711116198714476737485679966091074528040686563751073304171465035335915396635870170608407235231727871323812044352132902453861857541393005381745076910467034564755161054247571303396889299292908314529468856086227498242839495471097033646079614375962386665148200249270671312961673210966353025071608648991878072507661561853702094796900286310749246940570861708723425992086520390836565038440606566352033389031445323840280818767521924786727672656158325089931482879078867227689756522900068673696033192613826145010106139289346321325525600234590519727633709992196491069212375650500222273411393302875230716204071095264764433075651941495324969447383228561993147928850949941443273175718478724596501920467942894221822085697878422277151614782244354135145252470150829425835232071099387961914898989198056125216753857023652360976623327650914670973187530004987195552687467276192583902991179063579445866078473785631064937925457760796414680018809328920781354099744930863380432128906250000000000000000000000000000000000000000000000000000000000000000)]
    (combineCert (-258) (-258) [((0x80000000040,-256),37595669423012417069236797292670876678399956451808498131711415926918833572071813448287219334710277286124825197611115170851479227977413865417488681719840481187593701312699629053974579459798339809091877345147646158414861358708425737188805821714957989066631216387001812635879219061962845063481372280532910855312803939112860980696989859530131396199900827760883886064374585537944713401703206098054575925997728177414132391584995659223632788573733910741549841562634929804147340756309230089768032160678100217817645244883352950197378150351968148589062971360110052585853702786029167442437648652347367037967211134117395383973161860770808523989790016415346324420211622843676733349966045502886204046419734034635905586209030706997203641539863370046376849658262540489462869243510821102239853045493647422937142678345256996408352279104292392730712890625), ((0xc0000000000,-384),6162109301215726462435878966971824695435754432578003487163259563641812481973571147336085567278671140271150605415012910514125518014433562767212832876856282724989315238376933495150106900812623842329773712446785590389245040477321772956711116198714476737485679966091074528040686563751073304171465035335915396635870170608407235231727871323812044352132902453861857541393005381745076910467034564755161054247571303396889299292908314529468856086227498242839495471097033646079614375962386665148200249270671312961673210966353025071608648991878072507661561853702094796900286310749246940570861708723425992086520390836565038440606566352033389031445323840280818767521924786727672656158325089931482879078867227689756522900068673696033192613826145010106139289346321325525600234590519727633709992196491069212375650500222273411393302875230716204071095264764433075651941495324969447383228561993147928850949941443273175718478724596501920467942894221822085697878422277151614782244354135145252470150829425835232071099387961914898989198056125216753857023652360976623327650914670973187530004987195552687467276192583902991179063579445866078473785631064937925457760796414680018809328920781354099744930863380432128906250000000000000000000000000000000000000000000000000000000000000000)]
      (combineCert (-257) (-257) [((0x80000000000,-256),37595669423012417069236797292670876678399956451808498131711415926918833572071813448287219334710277286124825197611115170851479227977413865417488681719840481187593701312699629053974579459798339809091877345147646158414861358708425737188805821714957989066631216387001812635879219061962845063481372280532910855312803939112860980696989859530131396199900827760883886064374585537944713401703206098054575925997728177414132391584995659223632788573733910741549841562634929804147340756309230089768032160678100217817645244883352950197378150351968148589062971360110052585853702786029167442437648652347367037967211134117395383973161860770808523989790016415346324420211622843676733349966045502886204046419734034635905586209030706997203641539863370046376849658262540489462869243510821102239853045493647422937142678345256996408352279104292392730712890625)]
        (combineCert (-129) (-128) [((0x40000000000,-128),320671825919720815373552615673723906448451556478745279938694825324087339671326964987582175074849610945492534637537391109919074523564979923447326745250579809256167409724487971382706515077725529706077822125382013563142312002867692803157262742989497007926995658881552949408958493417815121313306847136534200760587833671370936695584896961213785472202509724650501711519915574142279048042158962061876081861555576324462890625)]
          (leafCert 260 (block (-2) 5 0x7e1f1783c6e171381c761b1582c66131180c7a1d168346a1512814721914824621110804) (-63) [((0x20000000000,-64),803835297111819847944552219524880034875560491341301053203278315979657865820829118310054475103412686550533024432874140155034644143566848640673804731223354692759863248967470441783220309042371809482574462890625)] (by decide +kernel))
          (leafCert 260 (block (-2) 5 0x7f1f97c3e6f1793c1e771b95c2e671391c0e7b1d96c366b1592c16731994c26631190c06) (-63) [((0x20000000000,-64),398927276609890928890250372729825514102847837891504409629970231065924841947918210332925129033979524915362174730793680995509138943762072813194000549527135702452254158011259829932971935125493444502353668212890625)] (by decide +kernel))
          (by decide +kernel))
        (combineCert (-129) (-128) [((0x40000000000,-128),117240326041067215082227147060343598725970295626105823791985604761162989270013581364445286790408031813891349601282548990450726788981182481208253136510157259096574261938709718816677778914136384227097179561430502349198700947222070613599335040579731897292393373725123237801441592761498458423967679587690583927144497129856355309149825984413831323347709478482475096959961082390064821857900145829489702009595930576324462890625)]
          (leafCert 260 (block (-2) 5 0x7e9f57a3d6e9753a1d769b55a2d669351a0d7a9d56a356a9552a15729954a25629150a05) (-63) [((0x20000000000,-64),23834982513620279741009913676322174325008345187347644501695491954657933985118839335483103058157344430663856386385235253600741345486208792208847256499412962330921464003145199238313294389867223799228668212890625)] (by decide +kernel))
          (leafCert 260 (block (-2) 5 0x7f9fd7e3f6f97d3e1f779bd5e2f6793d1e0f7b9dd6e376b95d2e177399d4e276391d0e07) (-63) [((0x20000000000,-64),4918834153709629025700700351480620884267350674826794051063360346723410003041854567751712209176149171931283255285080195184855633975769009434661228005768416086033915119142343556574369660452627576887607574462890625)] (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (combineCert (-1) (-1) [((0x40,0),1), ((0x40000000000,-128),163904763388622671729907277869291940866401959961491385313896928532911787846795921763426079851382079347342395211201355016253701475595244118306041564927031428821410695694060875624551004129046007157747344872621256564095396927057269612436633199289590689535259991778843268412070990557325208938665463336195314643074883028184013332520329594848597109286245523223050000000000000000000000000000000000000000000000000000000000000000)]
        (leafCert 260 (block 0 5 0x7d1e9743a6d169341a751a9542a65129140a7c1e170386c1613018741a15028641211008) 0 [((0x20,0),1), ((0x10000000010,-32),1305610780625625742193360572313194699089540629417247125134574821427789161351597719630545172000000000000000), ((0x20000000000,-64),121343157116869397300352151944746743561564653657351897113850550224989190155490269320424185130909783886540972725450770053743217534469834898146408609716410505290169654029788132620900000000000000000000000000000000)] (by decide +kernel))
        (leafCert 260 (block 0 5 0x7d9ed763b6d96d361b759ad562b6592d160b7c9e572396c9653219749a55229649251209) 0 [((0x20,0),1), ((0x10000000010,-32),4069611103123745920622461915172687473094774147647499714761841797150188466748774507699110164000000000000000), ((0x20000000000,-64),1350754070382072370371549081636527687464752387090918777149737298134606291288817012121364478212124270575365887982931755652863234497850990329940235812221876451537589026717089115814500000000000000000000000000000000)] (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (combineCert (-1) (-1) [((0x40,0),1)]
      (leafCert 260 (block 0 5 0x791c96432691492412711894422611090402781c16030681412010701814020601010000) 0 [((0x20,0),1)] (by decide +kernel))
      (leafCert 260 (block 0 5 0x799cd66336994d26137198d46236190d0603789c56231689452211709854221609050201) 0 [((0x20,0),1)] (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))
      (leafCert 260 (block 0 2 0x81c060500) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  · exact complete (combineCert (-3) (-3) [((0x124,0),1)]
      (combineCert (-2) (-2) [((0x120,0),1)]
    (combineCert (-1) (-1) [((0x100,0),1)]
      (combineCert (-1) 0 [((0x80,0),1)]
        (combineCert (-1) 1 [((0x40,0),1)]
          (leafCert 292 (block 0 5 0x7c1e170386c1613018741a15028641211008781c16030681412010701814020601010000) 2 [((0x20,0),1)] (by decide +kernel))
          (leafCert 292 (block 0 5 0x7e1f1783c6e171381c761b1582c66131180c7a1d168346a1512814721914824621110804) 2 [((0x20,0),1)] (by decide +kernel))
          (by decide +kernel))
        (combineCert (-1) 1 [((0x40,0),1)]
          (leafCert 292 (block 0 5 0x7d1e9743a6d169341a751a9542a65129140a791c96432691492412711894422611090402) 2 [((0x20,0),1)] (by decide +kernel))
          (leafCert 292 (block 0 5 0x7f1f97c3e6f1793c1e771b95c2e671391c0e7b1d96c366b1592c16731994c26631190c06) 2 [((0x20,0),1)] (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (combineCert (-1) 0 [((0x80,0),1)]
        (combineCert (-1) 1 [((0x40,0),1)]
          (leafCert 292 (block 0 5 0x7c9e572396c9653219749a55229649251209789c56231689452211709854221609050201) 2 [((0x20,0),1)] (by decide +kernel))
          (leafCert 292 (block 0 5 0x7e9f57a3d6e9753a1d769b55a2d669351a0d7a9d56a356a9552a15729954a25629150a05) 2 [((0x20,0),1)] (by decide +kernel))
          (by decide +kernel))
        (combineCert (-1) 1 [((0x40,0),1)]
          (leafCert 292 (block 0 5 0x7d9ed763b6d96d361b759ad562b6592d160b799cd66336994d26137198d46236190d0603) 2 [((0x20,0),1)] (by decide +kernel))
          (leafCert 292 (block 0 5 0x7f9fd7e3f6f97d3e1f779bd5e2f6793d1e0f7b9dd6e376b95d2e177399d4e276391d0e07) 2 [((0x20,0),1)] (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (leafCert 292 (block 0 5 0x8fc3e2f078dc2e27038ec362b058cc2623018f43a2d068d42a25028e43229048c4222100) (-1) [((0x20,0),1)] (by decide +kernel))
    (by decide +kernel))
      (leafCert 292 (block 0 2 0x91c864520) (-1) [((0x4,0),1)] (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)

end BinaryBlocks

open BinaryBlocks in
theorem OMA.solution : OMA.R_oeis_a397445_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  exact conclude n h2 (wins n h1 h2 h3)
