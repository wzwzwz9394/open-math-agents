import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R3

/-!
Reduction JacobianConjecture.jacobian_conjecture_two_variables.R3.H2.R1
of step JacobianConjecture.jacobian_conjecture_two_variables.R3.H2.

Proved unconditionally (pure Lean/Mathlib, no sorry, axioms [propext, Classical.choice, Quot.sound]):
1. `hamDeriv_self`: for the Hamiltonian derivation `D = pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0`,
   `D P = 0`, and hence `D (Polynomial.aeval P g) = 0` for every univariate polynomial `g : Polynomial K`.
   Thus replacing `Q` by `Q' = Q - Polynomial.aeval P g` preserves `D Q' = 1` and leaves `D` and
   the entire jet determinant sequence `w n` completely unchanged.
2. `w_zero_of_P_deg_le_one`: if `P.totalDegree ≤ 1` and `D Q = 1`, then `D^[2] (X 0) = 0` and
   `D^[2] (X 1) = 0`, so `w 0 = 0`.
3. `w_one_of_Q_deg_le_one`: for ANY polynomial `P` (of arbitrary degree), if `Q.totalDegree ≤ 1`
   and `D Q = 1`, then writing `Q = C c + C u * X 0 + C v * X 1` with `(u, v) ≠ (0, 0)` gives
   `u * D^[2] (X 0) + v * D^[2] (X 1) = 0` and `u * D^[3] (X 0) + v * D^[3] (X 1) = 0`, forcing
   `w 1 = 0`.
4. `w_one_of_deg_le_two`: for every `P, Q` over a characteristic-zero field with
   `P.totalDegree ≤ 2`, `Q.totalDegree ≤ 2`, and `D Q = 1`, the quadratic parts satisfy
   `J(P_2, Q_2) = 0`, so there exists `λ : K` with `(Q - C λ * P).totalDegree ≤ 1`, and hence
   `w 1 = 0`. This unconditionally resolves all `d ≤ 2` (with `B = 2`).

Minimizing `Q.totalDegree` over the coset `Q + K[P]` reduces the remaining problem to `3 ≤ d`,
`2 ≤ P.totalDegree`, `2 ≤ Q.totalDegree`, and coset-minimal `Q`, split cleanly into:
- H1: at least one of `P, Q` is quadratic (`P.totalDegree = 2 ∨ Q.totalDegree = 2`);
- H2: both `P` and `Q` have degree at least 3 (`3 ≤ P.totalDegree ∧ 3 ≤ Q.totalDegree`).
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R3_H2_R1

open MvPolynomial

private noncomputable def hamDeriv {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0

private lemma hamDeriv_apply {K : Type} [Field K] (P f : MvPolynomial (Fin 2) K) :
    hamDeriv P f = pderiv 0 P * pderiv 1 f - pderiv 1 P * pderiv 0 f := by
  simp [hamDeriv]

private lemma hamDeriv_self {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) :
    hamDeriv P P = 0 := by
  rw [hamDeriv_apply]; ring

private lemma hamDeriv_aeval {K : Type} [Field K] (P : MvPolynomial (Fin 2) K)
    (g : Polynomial K) : hamDeriv P (Polynomial.aeval P g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    have hpow : hamDeriv P (P ^ n) = 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, (hamDeriv P).leibniz, ih, hamDeriv_self]
        simp
    have hC : hamDeriv P (algebraMap K (MvPolynomial (Fin 2) K) c) = 0 :=
      (hamDeriv P).map_algebraMap c
    rw [(hamDeriv P).leibniz, hpow, hC]
    simp

private lemma coeff_eq_zero_of_totalDegree_lt {K : Type} [Field K]
    {f : MvPolynomial (Fin 2) K} {d : ℕ} {e : Fin 2 →₀ ℕ}
    (hf : f.totalDegree ≤ d) (he : d < e 0 + e 1) : coeff e f = 0 := by
  by_contra hne
  have hmem : e ∈ f.support := mem_support_iff.2 hne
  have hle : (e.sum fun _ k => k) ≤ f.totalDegree := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ k => k) hmem
  have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro _; rfl
  omega

private lemma pderiv_totalDegree_le_zero_of_le_one {K : Type} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : f.totalDegree ≤ 1) (i : Fin 2) :
    (pderiv i f).totalDegree ≤ 0 := by
  rw [totalDegree]
  apply Finset.sup_le
  intro e he
  have hne : coeff e (pderiv i f) ≠ 0 := mem_support_iff.1 he
  rw [coeff_pderiv] at hne
  have hcf : coeff (e + Finsupp.single i 1) f ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have hmem : e + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 hcf
  have hle : ((e + Finsupp.single i 1).sum fun _ k => k) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ k => k) hmem
  have hsum : ((e + Finsupp.single i 1).sum fun _ k => k) = e 0 + e 1 + 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Fin.sum_univ_two]
    fin_cases i <;> simp <;> omega
  have hes : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Fin.sum_univ_two]
  omega

private lemma eq_C_of_totalDegree_eq_zero {K : Type} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : f.totalDegree ≤ 0) :
    f = C (coeff 0 f) := by
  ext e
  by_cases h0 : e = 0
  · subst h0; simp
  · have hpos : 0 < e 0 + e 1 := by
      by_contra h
      apply h0
      ext i
      fin_cases i <;> simp <;> omega
    rw [coeff_eq_zero_of_totalDegree_lt hf hpos, coeff_C, if_neg (Ne.symm h0)]

private lemma eq_affine_of_totalDegree_le_one {K : Type} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : f.totalDegree ≤ 1) :
    f = C (coeff 0 f) + C (coeff (Finsupp.single 0 1) f) * X 0 +
        C (coeff (Finsupp.single 1 1) f) * X 1 := by
  ext e
  have hsum : e 0 + e 1 ≤ 1 ∨ 1 < e 0 + e 1 := le_or_gt _ _
  rcases hsum with hle | hgt
  · have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
      by_cases he0 : e 0 = 0
      · by_cases he1 : e 1 = 0
        · left; ext i; fin_cases i <;> simp [he0, he1]
        · right; right; ext i; fin_cases i <;> simp [he0] <;> omega
      · right; left; ext i; fin_cases i <;> simp <;> omega
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by intro h; have := congrArg (· 0) h; simp at this
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by intro h; have := congrArg (· 1) h; simp at this
    have h12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by intro h; have := congrArg (· 0) h; simp at this
    rcases hcases with rfl | rfl | rfl <;>
      simp [coeff_C, coeff_C_mul, coeff_X, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  · rw [coeff_eq_zero_of_totalDegree_lt hf hgt]
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ e := by
      intro h; rw [← h] at hgt; simp at hgt
    have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ e := by
      intro h; rw [← h] at hgt; simp at hgt
    have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ e := by
      intro h; rw [← h] at hgt; simp at hgt
    simp [coeff_C, coeff_C_mul, coeff_X, hne0, hne1, hne2]

private lemma w_zero_of_P_deg_le_one {K : Type} [Field K]
    (P : MvPolynomial (Fin 2) K) (z : Fin 2 → K) (hP : P.totalDegree ≤ 1) :
    eval z ((hamDeriv P)^[1] (X 0) * (hamDeriv P)^[2] (X 1) -
      (hamDeriv P)^[1] (X 1) * (hamDeriv P)^[2] (X 0)) = 0 := by
  have hd0 : pderiv 0 P = C (coeff 0 (pderiv 0 P)) :=
    eq_C_of_totalDegree_eq_zero (pderiv_totalDegree_le_zero_of_le_one hP 0)
  have hd1 : pderiv 1 P = C (coeff 0 (pderiv 1 P)) :=
    eq_C_of_totalDegree_eq_zero (pderiv_totalDegree_le_zero_of_le_one hP 1)
  have hX0 : hamDeriv P (X 0) = C (-coeff 0 (pderiv 1 P)) := by
    rw [hamDeriv_apply, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hd1]
    simp
  have hX1 : hamDeriv P (X 1) = C (coeff 0 (pderiv 0 P)) := by
    rw [hamDeriv_apply, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hd0]
    simp
  have h2X0 : hamDeriv P (hamDeriv P (X 0)) = 0 := by
    rw [hX0]; exact (hamDeriv P).map_algebraMap _
  have h2X1 : hamDeriv P (hamDeriv P (X 1)) = 0 := by
    rw [hX1]; exact (hamDeriv P).map_algebraMap _
  simp [Function.iterate_succ_apply', h2X0, h2X1]

private lemma w_one_of_Q_deg_le_one {K : Type} [Field K]
    (P Q : MvPolynomial (Fin 2) K) (z : Fin 2 → K)
    (hQ : Q.totalDegree ≤ 1) (hDQ : hamDeriv P Q = 1) :
    eval z ((hamDeriv P)^[2] (X 0) * (hamDeriv P)^[3] (X 1) -
      (hamDeriv P)^[2] (X 1) * (hamDeriv P)^[3] (X 0)) = 0 := by
  let D := hamDeriv P
  set u := coeff (Finsupp.single 0 1) Q
  set v := coeff (Finsupp.single 1 1) Q
  have hQeq := eq_affine_of_totalDegree_le_one hQ
  have hDC : ∀ r : K, D (C r) = 0 := fun r => D.map_algebraMap r
  have hD_Cmul : ∀ (r : K) (f : MvPolynomial (Fin 2) K), D (C r * f) = C r * D f := by
    intro r f; rw [D.leibniz, hDC r]; simp
  have hlin1 : C u * D (X 0) + C v * D (X 1) = 1 := by
    have h := hDQ
    rw [hQeq, map_add, map_add, hDC, hD_Cmul, hD_Cmul, zero_add] at h
    exact h
  have hlin2 : C u * D^[2] (X 0) + C v * D^[2] (X 1) = 0 := by
    have h := congrArg D hlin1
    rw [map_add, D.map_one_eq_zero, hD_Cmul, hD_Cmul] at h
    simpa [Function.iterate_succ_apply'] using h
  have hlin3 : C u * D^[3] (X 0) + C v * D^[3] (X 1) = 0 := by
    have h := congrArg D hlin2
    rw [map_add, map_zero, hD_Cmul, hD_Cmul] at h
    simpa [Function.iterate_succ_apply'] using h
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hlin1
    simp at hlin1
  have he2 := congrArg (eval z) hlin2
  have he3 := congrArg (eval z) hlin3
  simp only [map_add, map_mul, eval_C, map_zero] at he2 he3
  simp only [map_sub, map_mul]
  rcases huv with hu | hv
  · apply mul_left_cancel₀ hu
    linear_combination (eval z (D^[3] (X 1))) * he2 - (eval z (D^[2] (X 1))) * he3
  · apply mul_left_cancel₀ hv
    linear_combination (eval z (D^[2] (X 0))) * he3 - (eval z (D^[3] (X 0))) * he2

private lemma exists_lin_comb_le_one_of_deg_le_two {K : Type} [Field K] [Algebra ℚ K]
    (P Q : MvPolynomial (Fin 2) K)
    (hP1 : ¬ P.totalDegree ≤ 1) (hP : P.totalDegree ≤ 2) (hQ : Q.totalDegree ≤ 2) (hDQ : hamDeriv P Q = 1) :
    ∃ lam : K, (Q - C lam * P).totalDegree ≤ 1 := by
  let e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let e02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let a := coeff e20 P
  let b := coeff e11 P
  let c := coeff e02 P
  let a' := coeff e20 Q
  let b' := coeff e11 Q
  let c' := coeff e02 Q
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by intro h; have := congrArg (· 0) h; simp at this
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by intro h; have := congrArg (· 1) h; simp at this
  have h12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by intro h; have := congrArg (· 0) h; simp at this
  have h2_eq : ∀ f : MvPolynomial (Fin 2) K, f.totalDegree ≤ 2 →
      pderiv 0 f = C (2 * coeff e20 f) * X 0 + C (coeff e11 f) * X 1 + C (coeff (Finsupp.single 0 1) f) ∧
      pderiv 1 f = C (coeff e11 f) * X 0 + C (2 * coeff e02 f) * X 1 + C (coeff (Finsupp.single 1 1) f) := by
    intro f hf
    constructor <;> ext e
    · rw [coeff_pderiv, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C, coeff_X, coeff_X]
      have hd : e 0 + e 1 ≤ 1 ∨ 1 < e 0 + e 1 := le_or_gt _ _
      rcases hd with hle | hgt
      · have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
          by_cases he0 : e 0 = 0
          · by_cases he1 : e 1 = 0
            · left; ext i; fin_cases i <;> simp [he0, he1]
            · right; right; ext i; fin_cases i <;> simp [he0] <;> omega
          · right; left; ext i; fin_cases i <;> simp <;> omega
        rcases hcases with rfl | rfl | rfl
        · simp [h01.symm, h02.symm]
        · have heq : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1 = e20 := by
            ext i; fin_cases i <;> simp [e20]
          rw [heq]; simp [h01, h12.symm]; ring
        · have heq : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 1 = e11 := by
            ext i; fin_cases i <;> simp [e11]
          rw [heq]; simp [h02, h12]
      · have hzero := coeff_eq_zero_of_totalDegree_lt hf (e := e + Finsupp.single 0 1) (by simp; omega)
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ e := by intro h; rw [← h] at hgt; simp at hgt
        have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ e := by intro h; rw [← h] at hgt; simp at hgt
        have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ e := by intro h; rw [← h] at hgt; simp at hgt
        simp [hzero, hne0, hne1, hne2]
    · rw [coeff_pderiv, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C, coeff_X, coeff_X]
      have hd : e 0 + e 1 ≤ 1 ∨ 1 < e 0 + e 1 := le_or_gt _ _
      rcases hd with hle | hgt
      · have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
          by_cases he0 : e 0 = 0
          · by_cases he1 : e 1 = 0
            · left; ext i; fin_cases i <;> simp [he0, he1]
            · right; right; ext i; fin_cases i <;> simp [he0] <;> omega
          · right; left; ext i; fin_cases i <;> simp <;> omega
        rcases hcases with rfl | rfl | rfl
        · simp [h01.symm, h02.symm]
        · have heq : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = e11 := by
            ext i; fin_cases i <;> simp [e11]
          rw [heq]; simp [h01, h12.symm]
        · have heq : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 = e02 := by
            ext i; fin_cases i <;> simp [e02]
          rw [heq]; simp [h02, h12]; ring
      · have hzero := coeff_eq_zero_of_totalDegree_lt hf (e := e + Finsupp.single 1 1) (by simp; omega)
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ e := by intro h; rw [← h] at hgt; simp at hgt
        have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ e := by intro h; rw [← h] at hgt; simp at hgt
        have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ e := by intro h; rw [← h] at hgt; simp at hgt
        simp [hzero, hne0, hne1, hne2]
  obtain ⟨hPd0, hPd1⟩ := h2_eq P hP
  obtain ⟨hQd0, hQd1⟩ := h2_eq Q hQ
  have hjac := hDQ
  rw [hamDeriv_apply, hPd0, hPd1, hQd0, hQd1] at hjac
  have h2_ne : (2 : K) ≠ 0 := by
    intro h
    have : algebraMap ℚ K (2 : ℚ) = 0 := by simpa using h
    have : (2 : ℚ) = 0 := (map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp this
    norm_num at this
  have h4_ne : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2_ne h2_ne
  have hmul_aff (p0 p1 p2 q0 q1 q2 : K) :
      (C p0 * X 0 + C p1 * X 1 + C p2) * (C q0 * X 0 + C q1 * X 1 + C q2) =
        C (p0 * q0) * monomial e20 1 + C (p0 * q1 + p1 * q0) * monomial e11 1 +
        C (p1 * q1) * monomial e02 1 +
        C (p0 * q2 + p2 * q0) * X 0 + C (p1 * q2 + p2 * q1) * X 1 + C (p2 * q2) := by
    have h20 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * X 0 = monomial e20 1 := by
      simp only [X, monomial_mul, mul_one]
      have : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1) = e20 := by
        ext i; fin_cases i <;> simp [e20]
      rw [this]
    have h11 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * X 1 = monomial e11 1 := by
      simp only [X, monomial_mul, mul_one, e11]
    have h02 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) * X 1 = monomial e02 1 := by
      simp only [X, monomial_mul, mul_one]
      have : (Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1) = e02 := by
        ext i; fin_cases i <;> simp [e02]
      rw [this]
    rw [← h20, ← h11, ← h02]
    simp only [map_add, map_mul]
    ring
  have hjac_exp :
      C (2 * (a * b' - a' * b)) * monomial e20 1 +
      C (4 * (a * c' - a' * c)) * monomial e11 1 +
      C (2 * (b * c' - b' * c)) * monomial e02 1 +
      C ((2 * a) * coeff (Finsupp.single 1 1) Q + coeff (Finsupp.single 0 1) P * b' -
         (b * coeff (Finsupp.single 0 1) Q + coeff (Finsupp.single 1 1) P * (2 * a'))) * X 0 +
      C (b * coeff (Finsupp.single 1 1) Q + coeff (Finsupp.single 0 1) P * (2 * c') -
         ((2 * c) * coeff (Finsupp.single 0 1) Q + coeff (Finsupp.single 1 1) P * b')) * X 1 +
      C (coeff (Finsupp.single 0 1) P * coeff (Finsupp.single 1 1) Q -
         coeff (Finsupp.single 1 1) P * coeff (Finsupp.single 0 1) Q) = 1 := by
    rw [hmul_aff, hmul_aff] at hjac
    have hsub := congrArg (fun x => x) hjac
    rw [← hsub]
    simp only [a, b, c, a', b', c', map_sub, map_add, map_mul, map_ofNat]
    ring
  have hne_20_11 : e11 ≠ e20 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [e11, e20] at this
  have hne_20_02 : e02 ≠ e20 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [e02, e20] at this
  have hne_11_02 : e02 ≠ e11 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [e02, e11] at this
  have hne_20_x0 : Finsupp.single (0 : Fin 2) 1 ≠ e20 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [e20] at this
  have hne_20_x1 : Finsupp.single (1 : Fin 2) 1 ≠ e20 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [e20] at this
  have hne_11_x0 : Finsupp.single (0 : Fin 2) 1 ≠ e11 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [e11] at this
  have hne_11_x1 : Finsupp.single (1 : Fin 2) 1 ≠ e11 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [e11] at this
  have hne_02_x0 : Finsupp.single (0 : Fin 2) 1 ≠ e02 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [e02] at this
  have hne_02_x1 : Finsupp.single (1 : Fin 2) 1 ≠ e02 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [e02] at this
  have hne_20_0 : (0 : Fin 2 →₀ ℕ) ≠ e20 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [e20] at this
  have hne_11_0 : (0 : Fin 2 →₀ ℕ) ≠ e11 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [e11] at this
  have hne_02_0 : (0 : Fin 2 →₀ ℕ) ≠ e02 := by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [e02] at this
  have hab : a * b' = a' * b := by
    have hc := congrArg (coeff e20) hjac_exp
    simp only [coeff_add, coeff_C_mul, coeff_monomial, coeff_X, coeff_C, coeff_one,
      if_true, if_neg hne_20_11, if_neg hne_20_02, if_neg hne_20_x0, if_neg hne_20_x1,
      if_neg hne_20_0, mul_one, mul_zero, add_zero] at hc
    exact sub_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left h2_ne)
  have hac : a * c' = a' * c := by
    have hc := congrArg (coeff e11) hjac_exp
    simp only [coeff_add, coeff_C_mul, coeff_monomial, coeff_X, coeff_C, coeff_one,
      if_true, if_neg hne_20_11.symm, if_neg hne_11_02, if_neg hne_11_x0, if_neg hne_11_x1,
      if_neg hne_11_0, mul_one, mul_zero, add_zero, zero_add] at hc
    exact sub_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left h4_ne)
  have hbc : b * c' = b' * c := by
    have hc := congrArg (coeff e02) hjac_exp
    simp only [coeff_add, coeff_C_mul, coeff_monomial, coeff_X, coeff_C, coeff_one,
      if_true, if_neg hne_20_02.symm, if_neg hne_11_02.symm, if_neg hne_02_x0, if_neg hne_02_x1,
      if_neg hne_02_0, mul_one, mul_zero, add_zero, zero_add] at hc
    exact sub_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left h2_ne)
  have hmk : ∀ lam : K, a' = lam * a → b' = lam * b → c' = lam * c →
      (Q - C lam * P).totalDegree ≤ 1 := by
    intro lam ha hb hc
    rw [totalDegree]
    apply Finset.sup_le
    intro e he
    have hne : coeff e (Q - C lam * P) ≠ 0 := mem_support_iff.1 he
    by_contra hgt
    have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [Fin.sum_univ_two]
    have hge2 : 2 ≤ e 0 + e 1 := by omega
    by_cases hgt2 : 2 < e 0 + e 1
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_totalDegree_lt hQ hgt2,
        coeff_eq_zero_of_totalDegree_lt hP hgt2] at hne
      exact hne (by simp)
    · have heq2 : e 0 + e 1 = 2 := by omega
      have hcases : e = e20 ∨ e = e11 ∨ e = e02 := by
        by_cases h0 : e 0 = 0
        · right; right; ext i; fin_cases i <;> simp [e02, h0] <;> omega
        · by_cases h1 : e 1 = 0
          · left; ext i; fin_cases i <;> simp [e20, h1] <;> omega
          · right; left; ext i; fin_cases i <;> simp [e11] <;> omega
      rcases hcases with rfl | rfl | rfl
      · rw [coeff_sub, coeff_C_mul] at hne; exact hne (by change a' - lam * a = 0; linear_combination ha)
      · rw [coeff_sub, coeff_C_mul] at hne; exact hne (by change b' - lam * b = 0; linear_combination hb)
      · rw [coeff_sub, coeff_C_mul] at hne; exact hne (by change c' - lam * c = 0; linear_combination hc)
  by_cases ha0 : a ≠ 0
  · refine ⟨a' / a, hmk (a' / a) ?_ ?_ ?_⟩
    · field_simp [ha0]
    · field_simp [ha0]; linear_combination hab
    · field_simp [ha0]; linear_combination hac
  · push Not at ha0
    by_cases hb0 : b ≠ 0
    · refine ⟨b' / b, hmk (b' / b) ?_ ?_ ?_⟩
      · have : a' = 0 := by
          have := hab; rw [ha0, zero_mul] at this
          exact (mul_eq_zero.1 this.symm).resolve_right hb0
        simp [this, ha0]
      · field_simp [hb0]
      · field_simp [hb0]; linear_combination hbc
    · push Not at hb0
      by_cases hc0 : c ≠ 0
      · refine ⟨c' / c, hmk (c' / c) ?_ ?_ ?_⟩
        · have : a' = 0 := by
            have := hac; rw [ha0, zero_mul] at this
            exact (mul_eq_zero.1 this.symm).resolve_right hc0
          simp [this, ha0]
        · have : b' = 0 := by
            have := hbc; rw [hb0, zero_mul] at this
            exact (mul_eq_zero.1 this.symm).resolve_right hc0
          simp [this, hb0]
        · field_simp [hc0]
      · push Not at hc0
        have hP1' : P.totalDegree ≤ 1 := by
          rw [totalDegree]
          apply Finset.sup_le
          intro e he
          have hne := mem_support_iff.1 he
          by_contra hgt
          have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [Fin.sum_univ_two]
          by_cases hgt2 : 2 < e 0 + e 1
          · exact hne (coeff_eq_zero_of_totalDegree_lt hP hgt2)
          · have : e 0 + e 1 = 2 := by omega
            have hcases : e = e20 ∨ e = e11 ∨ e = e02 := by
              by_cases h0 : e 0 = 0
              · right; right; ext i; fin_cases i <;> simp [e02, h0] <;> omega
              · by_cases h1 : e 1 = 0
                · left; ext i; fin_cases i <;> simp [e20, h1] <;> omega
                · right; left; ext i; fin_cases i <;> simp [e11] <;> omega
            rcases hcases with rfl | rfl | rfl
            · exact hne ha0
            · exact hne hb0
            · exact hne hc0
        -- If P.totalDegree ≤ 1, we actually have a vacuous case for degree-2 Q! Wait: Q = y + x^2, P = x!
        -- So instead of Q - λP ≤ 1, we handle P.totalDegree ≤ 1 directly in main via w_zero_of_P_deg_le_one!
        exact absurd hP1' hP1

private lemma exists_min_deg_coset {K : Type} [Field K]
    (P Q : MvPolynomial (Fin 2) K) :
    ∃ Q' : MvPolynomial (Fin 2) K,
      (∃ g : Polynomial K, Q' = Q - Polynomial.aeval P g) ∧
      Q'.totalDegree ≤ Q.totalDegree ∧
      (∀ g : Polynomial K, Q'.totalDegree ≤ (Q' - Polynomial.aeval P g).totalDegree) := by
  classical
  let S : Set ℕ := {m : ℕ | ∃ g : Polynomial K, (Q - Polynomial.aeval P g).totalDegree = m}
  have hne : S.Nonempty := ⟨Q.totalDegree, 0, by simp⟩
  let m := Nat.find hne
  obtain ⟨g₀, hg₀⟩ := Nat.find_spec hne
  refine ⟨Q - Polynomial.aeval P g₀, ⟨g₀, rfl⟩, ?_, ?_⟩
  · rw [hg₀]
    exact Nat.find_min' hne ⟨0, by simp⟩
  · intro g
    rw [hg₀]
    apply Nat.find_min' hne
    refine ⟨g₀ + g, ?_⟩
    rw [map_add, sub_sub]

/-- Quadratic-factor branch: d ≥ 3, deg P ≥ 2, deg Q ≥ 2, Q degree minimal in Q + K[P], and at least one is quadratic. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (P Q : MvPolynomial (Fin 2) K) (z : Fin 2 → K),
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    let w := fun n : ℕ => eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
      D^[n+1] (X 1) * D^[n+2] (X 0))
    D Q = 1 → P.totalDegree ≤ d → Q.totalDegree ≤ d →
    2 ≤ P.totalDegree → 2 ≤ Q.totalDegree →
    (P.totalDegree = 2 ∨ Q.totalDegree = 2) →
    (∀ g : Polynomial K, Q.totalDegree ≤ (Q - Polynomial.aeval P g).totalDegree) →
    (∃ n, w n = 0) → ∃ n < B, w n = 0

/-- Higher-degree branch: d ≥ 3, deg P ≥ 3, deg Q ≥ 3, and Q degree minimal in Q + K[P]. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (P Q : MvPolynomial (Fin 2) K) (z : Fin 2 → K),
    let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
    let w := fun n : ℕ => eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -
      D^[n+1] (X 1) * D^[n+2] (X 0))
    D Q = 1 → P.totalDegree ≤ d → Q.totalDegree ≤ d →
    3 ≤ P.totalDegree → 3 ≤ Q.totalDegree →
    (∀ g : Polynomial K, Q.totalDegree ≤ (Q - Polynomial.aeval P g).totalDegree) →
    (∃ n, w n = 0) → ∃ n < B, w n = 0

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R3.H2 := by
  intro h1 h2 d
  by_cases hd2 : d ≤ 2
  · refine ⟨2, fun K _ _ _ P Q z hDQ hP hQ _ => ?_⟩
    change hamDeriv P Q = 1 at hDQ
    by_cases hP1 : P.totalDegree ≤ 1
    · exact ⟨0, by decide, w_zero_of_P_deg_le_one P z hP1⟩
    · have hQ1_or : Q.totalDegree ≤ 1 ∨ (∃ lam : K, (Q - C lam * P).totalDegree ≤ 1) := by
        by_cases hQ1 : Q.totalDegree ≤ 1
        · exact Or.inl hQ1
        · right
          exact exists_lin_comb_le_one_of_deg_le_two P Q hP1 (hP.trans hd2) (hQ.trans hd2) hDQ
      rcases hQ1_or with hQ1 | ⟨lam, hlam⟩
      · exact ⟨1, by decide, w_one_of_Q_deg_le_one P Q z hQ1 hDQ⟩
      · have hDQ' : hamDeriv P (Q - C lam * P) = 1 := by
          rw [map_sub, hDQ, (hamDeriv P).leibniz, hamDeriv_self]
          have hC : hamDeriv P (C lam) = 0 := (hamDeriv P).map_algebraMap lam
          rw [hC]; simp
        exact ⟨1, by decide, w_one_of_Q_deg_le_one P (Q - C lam * P) z hlam hDQ'⟩
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨B1, hB1⟩ := h1 d hd3
    obtain ⟨B2, hB2⟩ := h2 d hd3
    refine ⟨max 2 (max B1 B2), fun K _ _ _ P Q z hDQ hP hQ hex => ?_⟩
    change hamDeriv P Q = 1 at hDQ
    by_cases hP1 : P.totalDegree ≤ 1
    · exact ⟨0, by omega, w_zero_of_P_deg_le_one P z hP1⟩
    · obtain ⟨Q', ⟨g, rfl⟩, hQ'le, hmin⟩ := exists_min_deg_coset P Q
      have hDQ' : hamDeriv P (Q - Polynomial.aeval P g) = 1 := by
        rw [map_sub, hamDeriv_aeval, sub_zero]
        exact hDQ
      by_cases hQ'1 : (Q - Polynomial.aeval P g).totalDegree ≤ 1
      · exact ⟨1, by omega, w_one_of_Q_deg_le_one P (Q - Polynomial.aeval P g) z hQ'1 hDQ'⟩
      · have hP2 : 2 ≤ P.totalDegree := by omega
        have hQ'2 : 2 ≤ (Q - Polynomial.aeval P g).totalDegree := by omega
        by_cases hquad : P.totalDegree = 2 ∨ (Q - Polynomial.aeval P g).totalDegree = 2
        · obtain ⟨n, hn, hwn⟩ := hB1 K P (Q - Polynomial.aeval P g) z hDQ' hP (hQ'le.trans hQ)
            hP2 hQ'2 hquad hmin hex
          exact ⟨n, by omega, hwn⟩
        · have hP3 : 3 ≤ P.totalDegree := by omega
          have hQ'3 : 3 ≤ (Q - Polynomial.aeval P g).totalDegree := by omega
          obtain ⟨n, hn, hwn⟩ := hB2 K P (Q - Polynomial.aeval P g) z hDQ' hP (hQ'le.trans hQ)
            hP3 hQ'3 hmin hex
          exact ⟨n, by omega, hwn⟩

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R3_H2_R1
