import Mathlib.Algebra.Polynomial.Laurent

/-!
# Problem mo-191916: Periodic Kazhdan–Lusztig polynomials in affine type $\tilde{A}_1$

For the affine Weyl group of type $\tilde{A}_1$ (whose alcoves are indexed by $\mathbb{Z}$),
this formalizes the periodic Hecke module over $\mathbb{Z}[v, v^{-1}]$, its Kazhdan–Lusztig
generators $C_{s_0}, C_{s_1}$, and the explicit closed-form periodic Kazhdan–Lusztig
polynomials
$$p_{m,n}(v) = \begin{cases} 1 & m = n, \\ v & m = n - 1, \\ 0 & \text{otherwise.} \end{cases}$$
We state:
1. The quadratic Hecke relations $C_{s_0}^2 = (v + v^{-1}) C_{s_0}$ and
   $C_{s_1}^2 = (v + v^{-1}) C_{s_1}$.
2. The normalization, vanishing ($p_{m,n} = 0$ for $m > n$), and strict positivity
   ($p_{m,n} \in v\mathbb{Z}[v]$ for $m < n$) properties.
3. The explicit Deodhar–Soergel action / recurrence formulas for the periodic KL basis
   $P_n = \sum_m p_{m,n} A_m$:
   - for even $n$: $C_{s_0}(P_n) = (v + v^{-1}) P_n$ and $C_{s_1}(P_n) = P_{n+1} + P_{n-1}$,
   - for odd $n$: $C_{s_1}(P_n) = (v + v^{-1}) P_n$ and $C_{s_0}(P_n) = P_{n+1} + P_{n-1}$.
4. The exact eigencondition characterization and uniqueness of $P_n$ under normalization,
   support, strict positivity, and bar-invariance.
-/

namespace OMA.S_mo_191916

abbrev L := LaurentPolynomial ℤ

noncomputable def v : L := LaurentPolynomial.T 1
noncomputable def vinv : L := LaurentPolynomial.T (-1)

/-- Bar involution on `ℤ[v, v⁻¹]`, sending `v^d ↦ v^{-d}`. -/
noncomputable def bar (f : L) : L :=
  LaurentPolynomial.invert f

/-- Periodic Hecke algebra generator `C_{s₀}` acting on alcove-indexed series `ℤ → ℤ[v, v⁻¹]`. -/
noncomputable def C0 (x : ℤ → L) : ℤ → L := fun n =>
  if n % 2 = 0 then x (n - 1) + vinv * x n else x (n + 1) + v * x n

/-- Periodic Hecke algebra generator `C_{s₁}` acting on alcove-indexed series `ℤ → ℤ[v, v⁻¹]`. -/
noncomputable def C1 (x : ℤ → L) : ℤ → L := fun n =>
  if n % 2 = 0 then x (n + 1) + v * x n else x (n - 1) + vinv * x n

/-- Closed-form periodic Kazhdan–Lusztig polynomial `p_{m,n}(v)` for affine type `Ã₁`. -/
noncomputable def p (m n : ℤ) : L :=
  if m = n then 1 else if m = n - 1 then v else 0

/-- Periodic Kazhdan–Lusztig basis element `P_n = ∑_m p_{m,n} A_m`. -/
noncomputable def P (n : ℤ) : ℤ → L := fun m => p m n

theorem main :
    (∀ x : ℤ → L, C0 (C0 x) = fun n => (v + vinv) * C0 x n) ∧
    (∀ x : ℤ → L, C1 (C1 x) = fun n => (v + vinv) * C1 x n) ∧
    (∀ n : ℤ, p n n = 1) ∧
    (∀ m n : ℤ, m > n → p m n = 0) ∧
    (∀ m n : ℤ, m < n → ∀ d : ℤ, d ≤ 0 → (p m n).coeff d = 0) ∧
    (∀ n : ℤ, n % 2 = 0 → C0 (P n) = fun m => (v + vinv) * P n m) ∧
    (∀ n : ℤ, n % 2 = 0 → C1 (P n) = fun m => P (n + 1) m + P (n - 1) m) ∧
    (∀ n : ℤ, n % 2 = 1 → C1 (P n) = fun m => (v + vinv) * P n m) ∧
    (∀ n : ℤ, n % 2 = 1 → C0 (P n) = fun m => P (n + 1) m + P (n - 1) m) ∧
    (∀ (x : ℤ → L),
      (C0 x = fun m => (v + vinv) * x m) ↔ (∀ m : ℤ, m % 2 = 0 → x (m - 1) = v * x m)) ∧
    (∀ (x : ℤ → L),
      (C1 x = fun m => (v + vinv) * x m) ↔ (∀ m : ℤ, m % 2 = 1 → x (m - 1) = v * x m)) ∧
    (∀ (n : ℤ) (x : ℤ → L),
      n % 2 = 0 →
      x n = 1 →
      (∀ m : ℤ, m > n → x m = 0) →
      (C0 x = fun m => (v + vinv) * x m) →
      (∀ m : ℤ, m < n → m % 2 = 0 → bar (x m) = x m ∧ ∀ d : ℤ, d ≤ 0 → (x m).coeff d = 0) →
      x = P n) ∧
    (∀ (n : ℤ) (x : ℤ → L),
      n % 2 = 1 →
      x n = 1 →
      (∀ m : ℤ, m > n → x m = 0) →
      (C1 x = fun m => (v + vinv) * x m) →
      (∀ m : ℤ, m < n → m % 2 = 1 → bar (x m) = x m ∧ ∀ d : ℤ, d ≤ 0 → (x m).coeff d = 0) →
      x = P n) := by
  sorry

end OMA.S_mo_191916
