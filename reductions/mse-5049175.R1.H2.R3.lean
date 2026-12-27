import OMAReductions.R_mse_5049175_R1
import Mathlib

-- Reduction mse-5049175.R1.H2.R3 of step mse-5049175.R1.H2
-- Credit: @dchaplinsky

/-!
# Modular bounds for gcds of power sums

Source: https://math.stackexchange.com/questions/5049175
Related question: https://mathoverflow.net/questions/490214
Earlier 2-adic investigations are recorded in the project notes at
https://lefttosolve.com/p/mse-5049175, including the limitations of lifting
mixed pairs modulo four.

For even n the quotient by f 2 has an integral model of full degree modulo
two, with reduction (X+1)^(n-1) + X^(n-1). Euclidean subtraction handles
the common divisors of two such polynomials. Thus the rational gcd for
even n,m has degree at most gcd(n-1,m-1)+2. This proves the conjectured
answer, for example, for every positive power-of-two gap between even indices.

For odd m we use two integral models. The ordinary one gives a test for
mixed pairs, including every even index paired with 3*2^b-1 for b ≥ 1.
If m+1 is a power of two, a second model retains the leading term and
only the middle term below it. This handles every even partner and every
odd partner congruent to 1 modulo four.

The three hypotheses below describe what is still needed. All results
above the final case analysis are unconditional.
-/

namespace OMA.R_mse_5049175_R1_H2_R3

open Polynomial OMA.S_mse_5049175

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a1345ac0bfab2150047bbaa501270e40f2e89c68/reductions/mse-5049175.R2.lean
theorem degree_formula (number : ℕ) : (f number).natDegree = number + 1 := by
  have bdeg (index : ℕ) : (Polynomial.bernoulli index).natDegree = index := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun other greater => by simp [Polynomial.coeff_bernoulli, greater.not_ge])
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [Polynomial.coeff_bernoulli]
  rw [f, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_sub_C,
    Polynomial.natDegree_comp, bdeg]
  have shifted : ((X : ℚ[X]) + 1).natDegree = 1 := by simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : ℚ)
  simp [shifted]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a1345ac0bfab2150047bbaa501270e40f2e89c68/proofs/mse-5049175.R1.H1.lean
-- Original proof in #27995. Previous shortening in Left to Solve receipt 39407.
-- Perplexity Fable 5.2 High shortened the existing argument.
-- Independently checked for submission by Codex GPT-6.3 Astra.

lemma e0 {n : ℕ} (hn : 1 ≤ n) : (f n).eval 0 = 0 := by
  simp [f, bernoulli_eq_bernoulli'_of_ne_one (show n + 1 ≠ 1 by omega)]

lemma e1 (n : ℕ) : (f n).eval (-1) = 0 := by simp [f]

lemma eh {n : ℕ} (hn : 2 ≤ n) (he : Even n) : (f n).eval (-(1 / 2)) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub (n + 1) (1 / 2)
  rw [he.add_one.neg_one_pow, show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num] at h
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C,
    show (-(1 / 2) : ℚ) + 1 = 1 / 2 by norm_num,
    show (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) = 0 by linarith,
    Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd he.add_one (by omega), sub_zero,
    smul_zero]

lemma cop {a b : ℚ} (h : a ≠ b) : IsCoprime (X - C a : ℚ[X]) (X - C b) :=
  isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit

lemma b3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)

lemma f1 : f 1 = C (1 / 2 : ℚ) * ((X - C 0) * (X - C (-1))) := by
  apply Polynomial.funext
  intro r
  simp [f, Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose]
  ring

lemma f2 : f 2 = C (1 / 3 : ℚ) * ((X - C 0) * (X - C (-1)) * (X - C (-(1 / 2)))) := by
  apply Polynomial.funext
  intro r
  simp [f, Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose, b3]
  ring

lemma u {c : ℚ} (hc : c ≠ 0) {P Q : ℚ[X]} (h : P ∣ Q) : C c * P ∣ Q :=
  (isUnit_C.2 hc.isUnit).mul_left_dvd.2 h

theorem lower1 {n : ℕ} (hn : 1 ≤ n) : f 1 ∣ f n := by
  rw [f1]
  exact u (by norm_num) (IsCoprime.mul_dvd (cop (by norm_num))
      (dvd_iff_isRoot.2 (e0 hn)) (dvd_iff_isRoot.2 (e1 n)))

theorem lower2 {n : ℕ} (hn : 2 ≤ n) (he : Even n) : f 2 ∣ f n := by
  rw [f2]
  exact u (by norm_num) (IsCoprime.mul_dvd
      (IsCoprime.mul_left (cop (by norm_num)) (cop (by norm_num)))
      (IsCoprime.mul_dvd (cop (by norm_num))
        (dvd_iff_isRoot.2 (e0 (by omega))) (dvd_iff_isRoot.2 (e1 n)))
      (dvd_iff_isRoot.2 (eh hn he)))


/-- Even pairs with a possible residual factor. The range of
degrees to exclude is controlled by the gcd of the shifted indices. -/
def H1 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → n < m → Even n → Even m → 1 < (n-1).gcd (m-1) →
    ∀ G : ℚ[X], 4 ≤ G.natDegree → G.natDegree ≤ (n-1).gcd (m-1)+2 →
      G ∣ f n → G ∣ f m → False

/-- Odd pairs outside the two families separated by the middle binomial coefficient. -/
def H2 : Prop :=
  ∀ n m : ℕ, 5 ≤ n → n < m → Odd n → Odd m →
    (∀ k : ℕ, 2 ≤ k → n+1 = 2^k → (m+1)%4 ≠ 2) →
    (∀ k : ℕ, 2 ≤ k → m+1 = 2^k → (n+1)%4 ≠ 2) →
    gcd (f n) (f m) ∣ f 3

/-- Mixed pairs that survive the finite-field test, with the even index first. -/
def H3 : Prop :=
  ∀ n m : ℕ, 4 ≤ n → 5 ≤ m → Even n → Odd m → ¬ (n = 10 ∧ m = 9) →
    (∀ k : ℕ, 2 ≤ k → m+1 ≠ 2^k) →
    ¬ IsCoprime (((X+1)^(n-1)+X^(n-1)) : (ZMod 2)[X]) ((X+1)^(m+1)+X^(m+1)+1) →
    gcd (f n) (f m) ∣ f 1

lemma d (n : ℕ) (a : ℚ) :
    (derivative (f n)).eval a = (Polynomial.bernoulli n).eval (a + 1) := by
  simp [f, derivative_comp, Polynomial.derivative_bernoulli_add_one, mul_comp]
  field_simp

lemma sq {p : ℚ[X]} {a : ℚ} (h0 : p.eval a = 0) (h1 : (derivative p).eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 (show IsRoot p a from h0)
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 (show IsRoot q a by simpa using h1)
  exact ⟨r, by ring⟩

lemma f3 : f 3 = C (1 / 4 : ℚ) * ((X - C 0) ^ 2 * (X - C (-1)) ^ 2) := by
  apply Polynomial.funext
  intro r
  simp [f, Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose, b3,
    bernoulli_eq_bernoulli'_of_ne_one (show 4 ≠ 1 by norm_num)]
  ring

theorem lower3 {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) : f 3 ∣ f n := by
  rw [f3]
  exact u (by norm_num) (IsCoprime.mul_dvd (cop (by norm_num)).pow
      (sq (e0 (by omega)) (by simp [d, bernoulli'_eq_zero_of_odd ho (by omega)]))
      (sq (e1 n) (by simp [d, bernoulli_eq_zero_of_odd ho (by omega)])))

namespace Denominator

private theorem odd_sum (s : Finset ℕ) (h : ∀ p ∈ s, Odd p) :
    ∃ d : ℕ, Odd d ∧ ∃ c : ℤ, (c : ℚ) = (d : ℚ) * ∑ p ∈ s, (1 : ℚ) / p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, odd_one, 0, by simp⟩
  | @insert p s hp ih =>
    have op := h p (Finset.mem_insert_self _ _)
    have nz : (p : ℚ) ≠ 0 := by exact_mod_cast op.pos.ne'
    obtain ⟨d,hd,c,hc⟩ := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    refine ⟨p*d, op.mul hd, (d : ℤ) + p*c, ?_⟩
    rw [Finset.sum_insert hp]
    push_cast
    rw [hc]
    field_simp

/-- Separate the 1/2 term of the von Staudt-Clausen correction sum.
All remaining terms have an odd common denominator. -/
private theorem even_scaled {k : ℕ} (hk : 0 < k) (he : Even k) :
    ∃ d : ℕ, Odd d ∧ ∃ c : ℤ, (c : ℚ) = (d : ℚ) * (2 * _root_.bernoulli k) ∧
      (c : ZMod 2) = 1 := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  subst k
  let s := (Finset.range (2*m+2)).filter (fun p => p.Prime ∧ (p-1) ∣ 2*m)
  have mem : 2 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two, by simp⟩
  have rest : ∀ p ∈ s.erase 2, Odd p := by
    intro p hp
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hp
    exact (Finset.mem_filter.mp hs).2.1.odd_of_ne_two ne
  obtain ⟨d,hd,c,hc⟩ := odd_sum _ rest
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen m
  change (z : ℚ) = _root_.bernoulli (2*m) + ∑ p ∈ s, (1 : ℚ) / p at hz
  rw [← Finset.add_sum_erase _ _ mem] at hz
  refine ⟨d, hd, 2*((d : ℤ)*z-c)-d, ?_, ?_⟩
  · push_cast at hz ⊢
    rw [hz, hc]
    ring
  · push_cast
    rw [hd.natCast_zmod_two, show (2 : ZMod 2) = 0 by decide, zero_mul]
    decide

theorem scaled (k : ℕ) :
    ∃ d : ℕ, Odd d ∧ ∃ c : ℤ, (c : ℚ) = (d : ℚ) * (2 * _root_.bernoulli k) ∧
      (c : ZMod 2) = if k = 1 ∨ (0 < k ∧ Even k) then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, odd_one, 2, by norm_num [_root_.bernoulli_zero], by decide⟩
  by_cases h1 : k = 1
  · subst k
    exact ⟨1, odd_one, -1, by norm_num [_root_.bernoulli_one], by decide⟩
  by_cases he : Even k
  · obtain ⟨d,hd,c,hc,par⟩ := even_scaled hk he
    exact ⟨d, hd, c, hc, par.trans (if_pos (Or.inr ⟨hk,he⟩)).symm⟩
  · have eq := bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp he) (by omega)
    exact ⟨1, odd_one, 0, by simp [eq], by simp [h1,he]⟩

theorem common (n : ℕ) :
    ∃ d : ℕ, Odd d ∧ ∀ k ≤ n, ∃ c : ℤ,
      (c : ℚ) = (d : ℚ) * (2 * _root_.bernoulli k) ∧
      (c : ZMod 2) = if k = 1 ∨ (0 < k ∧ Even k) then 1 else 0 := by
  induction n with
  | zero =>
    obtain ⟨d,hd,h⟩ := scaled 0
    refine ⟨d, hd, ?_⟩
    intro k hk
    rwa [Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    obtain ⟨d,hd,H⟩ := ih
    obtain ⟨e,he,b,hb,pb⟩ := scaled (n+1)
    refine ⟨d*e, hd.mul he, ?_⟩
    intro k hk
    rcases lt_or_eq_of_le hk with lt | rfl
    · obtain ⟨c,hc,pc⟩ := H k (Nat.le_of_lt_succ lt)
      refine ⟨(e : ℤ)*c, ?_, ?_⟩
      · push_cast
        rw [hc]
        ring
      · rw [Int.cast_mul, Int.cast_natCast, he.natCast_zmod_two, one_mul, pc]
    · refine ⟨(d : ℤ)*b, ?_, ?_⟩
      · push_cast
        rw [hb]
        ring
      · rw [Int.cast_mul, Int.cast_natCast, hd.natCast_zmod_two, one_mul, pb]

end Denominator

open Polynomial
namespace Parity

theorem vanish {n i : ℕ} (he : Even n) (ho : Odd i) :
    (n.choose i : ZMod 2) = 0 := by
  cases n with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (by rw [Nat.odd_iff] at ho; omega : 0 < i), Nat.cast_zero]
  | succ n =>
    cases i with
    | zero => simp at ho
    | succ i =>
      have t := congrArg (Nat.cast : ℕ → ZMod 2) (Nat.add_one_mul_choose_eq n i)
      rw [Nat.cast_mul, Nat.cast_mul, he.natCast_zmod_two, ho.natCast_zmod_two,
        zero_mul, mul_one] at t
      exact t.symm

theorem even_coeff {n : ℕ} (hn : 2 ≤ n) (he : Even n) (j : ℕ) :
    ((X*(X+1)*((X+1)^(n-1)+X^(n-1)) : (ZMod 2)[X])).coeff (j+1) =
      if j+1 ≤ n+1 then
        (if n+1-(j+1) = 1 ∨ (0 < n+1-(j+1) ∧ Even (n+1-(j+1))) then 1 else 0) *
          ((n+1).choose (j+1) : ZMod 2)
      else 0 := by
  have eq : X*(X+1)*((X+1)^(n-1)+X^(n-1)) =
      (X*((X+1)^n+X^n)+X^n : (ZMod 2)[X]) := by
    conv_rhs => rw [show n = n-1+1 by omega, pow_succ, pow_succ]
    ring
  rw [eq, coeff_add, coeff_X_mul, coeff_add, coeff_X_add_one_pow, coeff_X_pow,
    coeff_X_pow, Nat.add_sub_add_right]
  by_cases hj : n < j
  · rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), add_zero, add_zero]
  rw [if_pos (by omega : j+1 ≤ n+1)]
  by_cases hjn : j = n
  · subst j
    simp [CharTwo.add_self_eq_zero]
  rw [if_neg hjn]
  by_cases hjn' : j+1 = n
  · have jo : Odd j := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
    rw [if_pos hjn', hjn', if_pos (Or.inl (by omega)), Nat.choose_succ_self_right,
        he.add_one.natCast_zmod_two, vanish he jo, zero_add, zero_add, one_mul]
  rw [if_neg hjn', add_zero, add_zero, Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add]
  rw [Nat.even_iff] at he
  by_cases hj2 : Even j
  · rw [if_pos (Or.inr ⟨by omega, (Nat.even_sub (by omega)).2
        (iff_of_true (Nat.even_iff.mpr he) hj2)⟩),
        vanish (Nat.even_iff.mpr he) hj2.add_one, one_mul, add_zero]
  · have hne : ¬ Even (n-j) := by
      rw [Nat.even_sub (by omega)]
      exact fun t => hj2 (t.mp (Nat.even_iff.mpr he))
    have ne1 : n-j ≠ 1 := by omega
    rw [if_neg (by tauto : ¬(n-j=1 ∨ 0 < n-j ∧ Even (n-j))),
      vanish (Nat.even_iff.mpr he) (Nat.not_even_iff_odd.mp hj2), zero_mul]

theorem odd_coeff {p : ℕ} (he : Even p) (j : ℕ) :
    (((X+1)^p+X^p+1 : (ZMod 2)[X])).coeff (j+1) =
      if j+1 ≤ p then
        (if p-(j+1) = 1 ∨ (0 < p-(j+1) ∧ Even (p-(j+1))) then 1 else 0) *
          (p.choose (j+1) : ZMod 2)
      else 0 := by
  rw [coeff_add, coeff_add, coeff_X_add_one_pow, coeff_X_pow, coeff_one]
  rcases lt_trichotomy (j+1) p with h|h|h
  · rw [if_neg h.ne, if_neg (by omega), add_zero, add_zero, if_pos h.le]
    by_cases hj : Even (j+1)
    · rw [if_pos (Or.inr ⟨by omega,(Nat.even_sub h.le).mpr (iff_of_true he hj)⟩),one_mul]
    · rw [vanish he (Nat.not_even_iff_odd.mp hj), mul_zero]
  · subst p
    simp [CharTwo.add_self_eq_zero]
  · rw [if_neg h.ne', if_neg (by omega), if_neg (by omega), Nat.choose_eq_zero_of_lt h]
    simp

end Parity

namespace Model

/-- An odd common denominator for twice the Bernoulli coefficients gives
an integral model. Removing the constant leaves every positive coefficient unchanged. -/
theorem clear (p : ℕ) (F : (ZMod 2)[X]) (hc : F.coeff 0 = 0)
    (hf : ∀ j : ℕ, F.coeff (j+1) =
      if j+1 ≤ p then
        (if p-(j+1) = 1 ∨ (0 < p-(j+1) ∧ Even (p-(j+1))) then 1 else 0) *
          (p.choose (j+1) : ZMod 2)
      else 0) :
    ∃ (d : ℕ) (A : ℤ[X]), Odd d ∧
      A.map (Int.castRingHom ℚ) = C (2*(d:ℚ)) *
        (Polynomial.bernoulli p - C ((Polynomial.bernoulli p).eval 0)) ∧
      A.map (Int.castRingHom (ZMod 2)) = F := by
  obtain ⟨d,hd,h⟩ := Denominator.common p
  choose c hq ht using fun i : ℕ => h (p-i) (Nat.sub_le _ _)
  let A : ℤ[X] := ∑ i ∈ Finset.range (p+1), monomial i (c i * (p.choose i : ℤ))
  have cf (i : ℕ) : A.coeff i = if i ≤ p then c i * (p.choose i : ℤ) else 0 := by
    simp [A, finsetSum_coeff, coeff_monomial, Finset.mem_range]
  refine ⟨d, A-C (A.eval 0), hd, ?_, ?_⟩
  · ext i
    cases i with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ i =>
      rw [coeff_map, coeff_sub, coeff_C, if_neg (Nat.succ_ne_zero i), sub_zero, cf, coeff_C_mul,
        coeff_sub, coeff_C, if_neg (Nat.succ_ne_zero i), sub_zero, Polynomial.coeff_bernoulli]
      split_ifs
      · simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, hq]
        ring
      · simp
  · ext i
    cases i with
    | zero => rw [hc, coeff_map, coeff_sub]; simp [coeff_zero_eq_eval_zero]
    | succ i =>
      rw [coeff_map, coeff_sub, coeff_C, if_neg (Nat.succ_ne_zero i), sub_zero, cf, hf]
      split <;> simp [ht]

theorem translate {n : ℕ} {a : ℚ} {A : ℤ[X]} {F : (ZMod 2)[X]} (ha : a ≠ 0)
    (hq : A.map (Int.castRingHom ℚ) = C a *
        (Polynomial.bernoulli (n+1) - C ((Polynomial.bernoulli (n+1)).eval 0)))
    (ht : A.map (Int.castRingHom (ZMod 2)) = F) (hinv : F.comp (X+1) = F) :
    ∃ P : ℤ[X], Associated (P.map (Int.castRingHom ℚ)) (f n) ∧
      P.map (Int.castRingHom (ZMod 2)) = F ∧ P.natDegree = n+1 := by
  let P := A.comp (X+1)
  have assoc : Associated (P.map (Int.castRingHom ℚ)) (f n) := by
    simp only [P, map_comp, Polynomial.map_add, map_X, Polynomial.map_one, hq, mul_comp,
      C_comp, sub_comp, f, smul_eq_C_mul]
    exact (associated_unit_mul_left _ _ (isUnit_C.mpr ha.isUnit)).trans
      (associated_unit_mul_left _ _ (isUnit_C.mpr (by positivity : 1/((n:ℚ)+1) ≠ 0).isUnit)).symm
  refine ⟨P, assoc, ?_, ?_⟩
  · simpa only [P, map_comp, Polynomial.map_add, map_X, Polynomial.map_one, ht] using hinv
  · rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
      natDegree_eq_of_degree_eq (degree_eq_degree_of_associated assoc), degree_formula]

theorem even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ∃ P : ℤ[X], Associated (P.map (Int.castRingHom ℚ)) (f n) ∧
      P.map (Int.castRingHom (ZMod 2)) = X*(X+1)*((X+1)^(n-1)+X^(n-1)) ∧
      P.natDegree = n+1 := by
  obtain ⟨d,A,hd,hq,ht⟩ := clear (n+1) _ (by simp) (Parity.even_coeff hn he)
  have dp := hd.pos
  refine translate (by positivity : 2*(d:ℚ) ≠ 0) hq ht ?_
  simp only [mul_comp, add_comp, X_comp, one_comp, pow_comp, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]
  ring

theorem odd {m : ℕ} (ho : Odd m) :
    ∃ P : ℤ[X], Associated (P.map (Int.castRingHom ℚ)) (f m) ∧
      P.map (Int.castRingHom (ZMod 2)) = (X+1)^(m+1)+X^(m+1)+1 ∧
      P.natDegree = m+1 := by
  obtain ⟨d,A,hd,hq,ht⟩ := clear (m+1) _
    (by simp [coeff_X_add_one_pow, coeff_X_pow, CharTwo.add_self_eq_zero])
    (Parity.odd_coeff ho.add_one)
  have dp := hd.pos
  refine translate (by positivity : 2*(d:ℚ) ≠ 0) hq ht ?_
  simp only [add_comp, X_comp, one_comp, pow_comp, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]
  ring

end Model

namespace Central

/-- The valuation of the binomial coefficient is k minus that of i.
It is exactly one only at the midpoint. -/
theorem half {k i : ℕ} (hk : 2 ≤ k) (hi : 0 < i) (hu : i < 2^k) :
    ∃ t : ℕ, (2^k).choose i = 2*t ∧
      (t : ZMod 2) = if i = 2^(k-1) then 1 else 0 := by
  have v := Nat.factorization_choose_prime_pow_add_factorization Nat.prime_two hu.le hi.ne'
  have lt : i.factorization 2 < k := by
    by_contra! h
    exact hu.not_ge (Nat.le_of_dvd hi ((Nat.prime_two.pow_dvd_iff_le_factorization hi.ne').mpr h))
  have pos := Nat.choose_pos hu.le
  obtain ⟨t,ht⟩ : 2 ∣ (2^k : ℕ).choose i :=
    (Nat.prime_two.dvd_iff_one_le_factorization pos.ne').mpr (by omega)
  have nz : t ≠ 0 := by omega
  rw [ht, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) nz, Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_same] at v
  refine ⟨t, ht, ?_⟩
  split
  next middle =>
    have eq : i.factorization 2 = k-1 := by rw [middle, Nat.factorization_pow_self Nat.prime_two]
    rw [ZMod.natCast_eq_one_iff_odd, ← Nat.not_even_iff_odd, even_iff_two_dvd,
      Nat.prime_two.dvd_iff_one_le_factorization nz]
    omega
  next other =>
    rw [ZMod.natCast_eq_zero_iff_even, even_iff_two_dvd,
      Nat.prime_two.dvd_iff_one_le_factorization nz]
    by_contra! h
    have dvd : 2^(k-1) ∣ i :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hi.ne').mpr (by omega)
    apply other
    apply Nat.eq_of_dvd_of_lt_two_mul hi.ne' dvd
    rwa [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

end Central

namespace Central
open Polynomial

/-- After clearing the odd denominators, only the leading and middle
coefficients survive modulo two. -/
theorem model {k : ℕ} (hk : 2 ≤ k) :
    ∃ (d : ℕ) (A : ℤ[X]), Odd d ∧
      A.map (Int.castRingHom ℚ) = C (d : ℚ) *
        (Polynomial.bernoulli (2^k) - C ((Polynomial.bernoulli (2^k)).eval 0)) ∧
      A.map (Int.castRingHom (ZMod 2)) = (X*(X+1))^(2^(k-1)) := by
  let n : ℕ := 2^k
  let q : ℕ := 2^(k-1)
  have size : n = q+q := by
    calc
      n = (2:ℕ)^(k-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = q+q := by rw [pow_succ,mul_two]
  have pos : 0 < q := by dsimp [q]; positivity
  have large : q < n := by omega
  have ev : Even q := even_two.pow_of_ne_zero (show k-1 ≠ 0 by omega)
  obtain ⟨d,hd,common⟩ := Denominator.common n
  have lift (i : ℕ) (hi : i ≤ n) : ∃ z : ℤ,
      (z : ℚ) = (if i = 0 then 0 else
        (d : ℚ) * (_root_.bernoulli (n-i) * n.choose i)) ∧
      (z : ZMod 2) = (if i = n then 1 else 0) + (if i = q then 1 else 0) := by
    by_cases zero : i = 0
    · exact ⟨0, by simp [zero], by simp [zero,pos.ne,(pos.trans large).ne]⟩
    rw [if_neg zero]
    rcases lt_or_eq_of_le hi with lt|rfl
    · rw [if_neg lt.ne, zero_add]
      obtain ⟨t,bt,pt⟩ := half (i:=i) hk (by omega) lt
      change n.choose i = 2*t at bt
      change (t : ZMod 2) = if i = q then 1 else 0 at pt
      obtain ⟨c,hc,pc⟩ := common (n-i) (Nat.sub_le _ _)
      refine ⟨(t:ℤ)*c, ?_, ?_⟩
      · rw [bt]
        push_cast
        rw [hc]
        ring
      · rw [Int.cast_mul,Int.cast_natCast,pt]
        by_cases mid : i = q
        · have e : n-i = q := by omega
          rw [if_pos mid,one_mul,pc,e,if_pos (Or.inr ⟨pos,ev⟩)]
        · rw [if_neg mid,zero_mul]
    · refine ⟨d, ?_, ?_⟩
      · simp [_root_.bernoulli_zero]
      · rw [Int.cast_natCast,hd.natCast_zmod_two,if_pos rfl,if_neg large.ne',add_zero]
  choose! w hw using lift
  let A : ℤ[X] := ∑ i ∈ Finset.range (n+1), monomial i (w i)
  have coeffs (i : ℕ) : A.coeff i = if i ≤ n then w i else 0 := by
    simp [A,finsetSum_coeff,coeff_monomial]
  refine ⟨d,A,hd,?_,?_⟩
  · ext i
    simp only [coeff_map, Int.coe_castRingHom, coeffs, coeff_C_mul, coeff_sub,
      coeff_bernoulli, coeff_C, Polynomial.bernoulli_eval_zero]
    by_cases hi : i ≤ n
    · rw [if_pos hi, (hw i hi).1]
      by_cases zero : i = 0
      · simp [zero]
      · simp [zero, show i ≤ 2^k from hi, n]
    · have h : ¬ i ≤ 2^k := hi
      simp [hi,h,show i ≠ 0 by omega]
  · have frob : ((X*(X+1))^q : (ZMod 2)[X]) = X^n + X^q := by
      have add : ((X+1)^q : (ZMod 2)[X]) = X^q + 1 := by
        simpa only [one_pow] using add_pow_char_pow (X : (ZMod 2)[X]) 1 2 (k-1)
      rw [mul_pow,add,mul_add,← pow_add,mul_one,size]
    rw [frob]
    ext i
    simp only [coeff_map,Int.coe_castRingHom,coeffs,coeff_add,coeff_X_pow]
    by_cases hi : i ≤ n
    · rw [if_pos hi]
      exact (hw i hi).2
    · rw [if_neg hi,Int.cast_zero,if_neg (show i ≠ n by omega),
        if_neg (show i ≠ q by omega),zero_add]

end Central

namespace Model
theorem power {m k : ℕ} (hm : m+1 = 2^k) (hk : 2 ≤ k) :
    ∃ P : ℤ[X], Associated (P.map (Int.castRingHom ℚ)) (f m) ∧
      P.map (Int.castRingHom (ZMod 2)) = (X*(X+1))^(2^(k-1)) ∧ P.natDegree = m+1 := by
  obtain ⟨d,A,hd,hq,ht⟩ := Central.model hk
  rw [← hm] at hq
  have dp := hd.pos
  refine translate (by positivity : (d:ℚ) ≠ 0) hq ht ?_
  simp only [mul_comp, add_comp, X_comp, one_comp, pow_comp, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, mul_comm (X+1) X]
end Model

namespace Strip
open Polynomial

theorem residual {P : ℤ[X]} {n : ℕ} (hn : 2 ≤ n) (hdeg : P.natDegree = n+1)
    (hf : ((X*(X+1)*(2*X+1) : ℚ[X])) ∣ P.map (Int.castRingHom ℚ))
    (hmod : P.map (Int.castRingHom (ZMod 2)) = (X*(X+1)*((X+1)^(n-1)+X^(n-1)))) :
    ∃ A : ℤ[X], P = X*(X+1)*(2*X+1)*A ∧
      A.map (Int.castRingHom (ZMod 2)) = (X+1)^(n-1)+X^(n-1) ∧ A.natDegree = n-2 := by
  have hlin : IsPrimitive (2*X+1 : ℤ[X]) := by
    intro r hr
    apply isUnit_of_dvd_one
    simpa using (C_dvd_iff_dvd_coeff _ _).mp hr 0
  have hmon : Monic (X+1 : ℤ[X]) := by simpa using monic_X_add_C (1 : ℤ)
  have hprim : IsPrimitive (X*(X+1)*(2*X+1) : ℤ[X]) :=
    (monic_X.isPrimitive.mul hmon.isPrimitive).mul hlin
  have hdvd : X*(X+1)*(2*X+1) ∣ P := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr
    simpa using hf
  obtain ⟨A, hA⟩ := hdvd
  refine ⟨A, hA, ?_, ?_⟩
  · have htwo : (2 : (ZMod 2)[X]) = 0 := by
      rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0]
    have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
      simpa using X_add_C_ne_zero (1 : ZMod 2)
    rw [hA] at hmod
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero hne)
    simpa [htwo] using hmod
  · have hnz : A ≠ 0 := by
      intro hz
      rw [hA, hz, mul_zero, natDegree_zero] at hdeg
      omega
    have d : (X*(X+1)*(2*X+1) : ℤ[X]).natDegree = 3 := by compute_degree!
    rw [hA, natDegree_mul hprim.ne_zero hnz, d] at hdeg
    omega

end Strip

namespace Difference
open Polynomial

theorem nonzero {a : ℕ} (h : 0 < a) :
    (((X+1)^a + X^a) : (ZMod 2)[X]) ≠ 0 := by
  intro eq
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) eq
  simp [coeff_X_add_one_pow, coeff_X_pow, h.ne] at hc

theorem degree_le (a : ℕ) :
    (((X+1)^a + X^a) : (ZMod 2)[X]).natDegree ≤ a-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_add, coeff_X_add_one_pow, coeff_X_pow]
  by_cases eq : i = a
  · rw [eq, if_pos rfl, Nat.choose_self, Nat.cast_one, CharTwo.add_self_eq_zero]
  · rw [if_neg eq, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, add_zero]

theorem degree {a : ℕ} (h : Odd a) :
    (((X+1)^a + X^a) : (ZMod 2)[X]).natDegree = a-1 := by
  have ha : 1 ≤ a := by obtain ⟨k,hk⟩ := h; omega
  apply (degree_le a).antisymm
  apply le_natDegree_of_ne_zero
  rw [coeff_add, coeff_X_add_one_pow, coeff_X_pow, if_neg (by omega), add_zero,
      Nat.choose_symm ha, Nat.choose_one_right]
  exact ZMod.natCast_ne_zero_iff_odd.mpr h

/-- Subtracting the smaller exponent preserves every common divisor.
The factor y^b can be cancelled because x and y are coprime. -/
private theorem reduce {R : Type*} [CommRing R] {x y d : R} {a b : ℕ}
    (h : IsCoprime x y) (le : b ≤ a) (ha : d ∣ x^a - y^a)
    (hb : d ∣ x^b - y^b) : d ∣ x^(a-b) - y^(a-b) := by
  have hp : IsCoprime (x^b - y^b) (y^b) := by
    simpa only [one_mul] using
      (IsCoprime.sub_mul_right_left_iff (z := (1:R))).mpr
        (show IsCoprime (x^b) (y^b) from h.pow)
  apply (hp.of_isCoprime_of_dvd_left hb).dvd_of_dvd_mul_left
  have idn : y^b * (x^(a-b)-y^(a-b)) = (x^a-y^a) - x^(a-b)*(x^b-y^b) := by
    calc
      _ = (x^(a-b)*x^b-y^(a-b)*y^b) - x^(a-b)*(x^b-y^b) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, Nat.sub_add_cancel le]
  rw [idn]
  exact dvd_sub ha (dvd_mul_of_dvd_right hb _)

private theorem reduce_gcd {R : Type*} [CommRing R] {x y d : R} {a b : ℕ}
    (h : IsCoprime x y) (ha : d ∣ x^a - y^a) (hb : d ∣ x^b - y^b) :
    d ∣ x^(a.gcd b) - y^(a.gcd b) := by
  generalize he : a+b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases h0 : a = 0
    · simpa only [h0,Nat.gcd_zero_left] using hb
    by_cases h1 : b = 0
    · simpa only [h1,Nat.gcd_zero_right] using ha
    rcases le_total b a with le | le
    · rw [← Nat.gcd_sub_self_left le]
      exact ih (a-b+b) (by omega) (reduce h le ha hb) hb rfl
    · rw [← Nat.gcd_sub_self_right le]
      exact ih (a+(b-a)) (by omega) ha (reduce h le hb ha) rfl

theorem common_dvd {a b : ℕ} {d : (ZMod 2)[X]}
    (ha : d ∣ (X+1)^a + X^a) (hb : d ∣ (X+1)^b + X^b) :
    d ∣ (X+1)^(a.gcd b) + X^(a.gcd b) := by
  have hp : IsCoprime ((X+1) : (ZMod 2)[X]) X := ⟨1,-1,by ring⟩
  rw [← CharTwo.sub_eq_add] at ha hb ⊢
  exact reduce_gcd hp ha hb

theorem coprime {a b : ℕ} (h : Nat.Coprime a b) :
    IsCoprime (((X+1)^a + X^a) : (ZMod 2)[X]) ((X+1)^b + X^b) := by
  apply IsRelPrime.isCoprime
  intro d ha hb
  have hd := common_dvd ha hb
  rw [h.gcd_eq_one,pow_one,pow_one,← CharTwo.sub_eq_add, add_sub_cancel_left] at hd
  exact isUnit_iff_dvd_one.mpr hd

private theorem scale {a b : ℕ} (h : a ∣ b) :
    (((X+1)^a + X^a) : (ZMod 2)[X]) ∣ (X+1)^b + X^b := by
  obtain ⟨k,rfl⟩ := h
  simpa only [pow_mul,CharTwo.sub_eq_add] using
    sub_dvd_pow_sub_pow (((X+1)^a) : (ZMod 2)[X]) (X^a) k

/-- The gcd of the two differences is associated to the difference
at the gcd of their exponents, even if an exponent is zero. -/
theorem gcd_associated (a b : ℕ) :
    Associated (gcd (((X+1)^a + X^a) : (ZMod 2)[X]) ((X+1)^b + X^b))
      ((X+1)^(a.gcd b) + X^(a.gcd b)) := by
  apply associated_of_dvd_dvd
  · exact common_dvd (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  · exact dvd_gcd (scale (Nat.gcd_dvd_left a b)) (scale (Nat.gcd_dvd_right a b))

theorem degree_gcd_le (a b : ℕ) :
    (gcd (((X+1)^a + X^a) : (ZMod 2)[X]) ((X+1)^b + X^b)).natDegree ≤ a.gcd b - 1 := by
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (gcd_associated a b))]
  exact degree_le _

theorem degree_gcd {a b : ℕ} (h : Odd (a.gcd b)) :
    (gcd (((X+1)^a + X^a) : (ZMod 2)[X]) ((X+1)^b + X^b)).natDegree = a.gcd b - 1 := by
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (gcd_associated a b))]
  exact degree h

end Difference

namespace Sparse
open Polynomial

theorem mixed {n a b : ℕ} (hn : 0 < n) (hab : b < a) (hc : Nat.Coprime n (2^a-2^b)) :
    IsCoprime (((X+1)^n + X^n) : (ZMod 2)[X])
      ((X+1)^(2^a + 2^b) + X^(2^a + 2^b) + 1) := by
  have hp : IsCoprime (X+1 : (ZMod 2)[X]) X := ⟨1,-1,by ring⟩
  have hpow : IsCoprime ((X+1 : (ZMod 2)[X])^n) (X^n) := hp.pow
  have hx : IsCoprime (((X+1)^n + X^n) : (ZMod 2)[X]) X := by
    apply (IsCoprime.pow_right_iff hn).mp
    simpa only [mul_one] using hpow.add_mul_left_left 1
  have hy : IsCoprime (((X+1)^n + X^n) : (ZMod 2)[X]) (X+1) := by
    apply (IsCoprime.pow_right_iff hn).mp
    simpa only [mul_one] using hpow.symm.mul_add_left_left 1
  have hle : 2^b ≤ 2^a := Nat.pow_le_pow_right (by decide) hab.le
  have hfactor : ((X+1)^(2^a + 2^b) + X^(2^a + 2^b) + 1 : (ZMod 2)[X]) =
      X^(2^b) * (X+1)^(2^b) * ((X+1)^(2^a-2^b) + X^(2^a-2^b)) := by
    calc
      _ = X^(2^b) * (X+1)^(2^a) + (X+1)^(2^b) * X^(2^a) + (1+1) := by
        rw [pow_add, pow_add]
        simp only [add_pow_char_pow, one_pow]
        ring
      _ = X^(2^b) * (X+1)^(2^a) + (X+1)^(2^b) * X^(2^a) := by
        rw [CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by
        conv_lhs => rw [← Nat.add_sub_of_le hle, pow_add, pow_add]
        ring
  rw [hfactor]
  exact (hx.pow_right.mul_right hy.pow_right).mul_right (Difference.coprime hc)

theorem three {n b : ℕ} (hn : Odd n) :
    IsCoprime (((X+1)^n + X^n) : (ZMod 2)[X])
      ((X+1)^(3*2^b) + X^(3*2^b) + 1) := by
  rw [show 3*2^b = 2^(b+1)+2^b by ring]
  apply mixed hn.pos (Nat.lt_succ_self _)
  rw [pow_succ, show 2^b*2 - 2^b = 2^b by omega]
  exact hn.coprime_two_right.pow_right _

end Sparse

namespace Transfer
open Polynomial

theorem coprime {P Q : ℤ[X]}
    (hdeg : (P.map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree)
    (hnz : P.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (hcop : IsCoprime (P.map (Int.castRingHom (ZMod 2))) (Q.map (Int.castRingHom (ZMod 2)))) :
    IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) := by
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hp : P ≠ 0 := by
    intro he
    exact hnz (he ▸ Polynomial.map_zero _)
  by_contra hbad
  have hz : resultant (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) = 0 :=
    resultant_eq_zero_iff.mpr ⟨Or.inl ((Polynomial.map_ne_zero_iff inj).mpr hp), hbad⟩
  rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj,
    resultant_map_map] at hz
  have hzero : resultant P Q = 0 := inj (hz.trans (map_zero _).symm)
  -- A degree drop on the right contributes a power of the left leading coefficient.
  have hle : (Q.map (Int.castRingHom (ZMod 2))).natDegree ≤ Q.natDegree :=
    natDegree_map_le
  have hmod := congrArg (Int.castRingHom (ZMod 2)) hzero
  rw [map_zero, ← resultant_map_map, ← hdeg, ← Nat.add_sub_cancel' hle,
    resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree] at hmod
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hnz))
    (resultant_ne_zero _ _ hcop) hmod

end Transfer

namespace Transfer
open Polynomial

/-- Clear denominators of a rational polynomial and take its primitive part. -/
private theorem integral_factor (D : ℚ[X]) :
    ∃ A : ℤ[X], A.IsPrimitive ∧ D.natDegree ≤ A.natDegree ∧
      A.map (Int.castRingHom ℚ) ∣ D := by
  let F := IsLocalization.integerNormalization (nonZeroDivisors ℤ) D
  obtain ⟨b,hb,hF⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) D
  rw [mem_nonZeroDivisors_iff_ne_zero] at hb
  have bq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hF
  change F.map (Int.castRingHom ℚ) = C (b : ℚ) * D at hF
  refine ⟨F.primPart, F.isPrimitive_primPart, ?_, ?_⟩
  · have le : (F.map (Int.castRingHom ℚ)).natDegree ≤ F.natDegree := natDegree_map_le
    rw [hF, natDegree_C_mul bq] at le
    rwa [natDegree_primPart]
  · have dvd := Polynomial.map_dvd (Int.castRingHom ℚ) F.primPart_dvd
    rw [hF] at dvd
    exact (isUnit_C.mpr bq.isUnit).dvd_mul_left.mp dvd

/-- If a product keeps its degree, neither factor can lose degree. -/
private theorem factor_degree {P A : ℤ[X]} (dvd : A ∣ P)
    (hdeg : (P.map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree)
    (hnz : P.map (Int.castRingHom (ZMod 2)) ≠ 0) :
    A.natDegree ≤ (A.map (Int.castRingHom (ZMod 2))).natDegree := by
  obtain ⟨B,rfl⟩ := dvd
  rw [Polynomial.map_mul] at hnz hdeg
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hnz
  have ha0 : A ≠ 0 := by intro h; simp [h] at ha
  have hb0 : B ≠ 0 := by intro h; simp [h] at hb
  rw [natDegree_mul ha hb, natDegree_mul ha0 hb0] at hdeg
  have le : (B.map (Int.castRingHom (ZMod 2))).natDegree ≤ B.natDegree := natDegree_map_le
  omega

theorem gcd_bound {P Q : ℤ[X]}
    (hdeg : (P.map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree)
    (hnz : P.map (Int.castRingHom (ZMod 2)) ≠ 0) :
    (gcd (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))).natDegree ≤
    (gcd (P.map (Int.castRingHom (ZMod 2))) (Q.map (Int.castRingHom (ZMod 2)))).natDegree := by
  obtain ⟨A,prim,deg,dvd⟩ := integral_factor
    (gcd (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)))
  have hp : A ∣ P := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A P prim).mpr
    (dvd.trans (gcd_dvd_left _ _))
  have hq : A ∣ Q := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A Q prim).mpr
    (dvd.trans (gcd_dvd_right _ _))
  refine deg.trans ((factor_degree hp hdeg hnz).trans ?_)
  exact natDegree_le_of_dvd
    (dvd_gcd (Polynomial.map_dvd _ hp) (Polynomial.map_dvd _ hq)) (gcd_ne_zero_of_left hnz)

end Transfer

namespace Half
open Polynomial

/-- At every positive even index the scaled Bernoulli number has odd numerator. -/
theorem number_ne_zero {p : ℕ} (hp : 0 < p) (he : Even p) :
    _root_.bernoulli p ≠ 0 := by
  obtain ⟨d,_,c,hc,par⟩ := Denominator.scaled p
  rw [if_pos (Or.inr ⟨hp,he⟩)] at par
  intro zero
  rw [zero,mul_zero,mul_zero] at hc
  have cz : c = 0 := by exact_mod_cast hc
  rw [cz,Int.cast_zero] at par
  exact zero_ne_one par

/-- Duplication at one half multiplies the constant term by 2/2^p−1. -/
theorem unequal {p : ℕ} (hp : 4 ≤ p) (he : Even p) :
    (Polynomial.bernoulli p).eval (1/2 : ℚ) ≠ (Polynomial.bernoulli p).eval 0 := by
  intro h
  have eq : bernoulliFun p 2⁻¹ = bernoulliFun p 0 := by
    have e := congrArg (algebraMap ℚ ℝ) h
    rw [← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply] at e
    simpa [bernoulliFun] using e
  rw [bernoulliFun_eval_half,bernoulliFun_eval_zero] at eq
  have nz : ((_root_.bernoulli p : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast number_ne_zero (by omega : 0 < p) he
  have factor : (2:ℝ)/2^p-1 = 1 := mul_right_cancel₀ nz (eq.trans (one_mul _).symm)
  have large : 1 < (2:ℝ)^p := one_lt_pow₀ (by norm_num) (by omega)
  have small : (2:ℝ)/2^p < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

end Half

namespace Edge
open Polynomial

private theorem ends {n : ℕ} (hn : 0 < n) :
    IsCoprime (X*(X+1) : (ZMod 2)[X]) ((X+1)^n + X^n) := by
  have hp : IsCoprime (X+1 : (ZMod 2)[X]) X := ⟨1,-1,by ring⟩
  have hpow : IsCoprime ((X+1 : (ZMod 2)[X])^n) (X^n) := hp.pow
  apply IsCoprime.symm
  apply IsCoprime.mul_right
  · apply (IsCoprime.pow_right_iff hn).mp
    simpa only [mul_one] using hpow.add_mul_left_left 1
  · apply (IsCoprime.pow_right_iff hn).mp
    simpa only [mul_one] using hpow.symm.mul_add_left_left 1

theorem even_bound {n N : ℕ} (hn : 0 < n) :
    gcd ((X*(X+1) : (ZMod 2)[X])^N) (X*(X+1)*((X+1)^n+X^n)) ∣ X*(X+1) := by
  exact ((ends hn).pow_left.of_isCoprime_of_dvd_left
    (gcd_dvd_left _ _)).dvd_of_dvd_mul_right (gcd_dvd_right _ _)

theorem odd_bound {p N : ℕ} (hp : 4 < p) (h : p % 4 = 2) :
    gcd ((X*(X+1) : (ZMod 2)[X])^N) ((X+1)^p+X^p+1) ∣ (X*(X+1))^2 := by
  let q := p/2
  have hq : 2 < q := by dsimp [q]; omega
  have he : p = q*2 := by dsimp [q]; omega
  have ho : Odd q := ⟨p/4, by dsimp [q]; omega⟩
  have hn : q ≠ 0 := by omega
  have div : X*(X+1) ∣ ((X+1)^q+X^q+1 : (ZMod 2)[X]) := by
    have hc : IsCoprime X (X+1 : (ZMod 2)[X]) := ⟨-1,1,by ring⟩
    apply hc.mul_dvd
    · rw [add_right_comm]
      apply dvd_add _ (dvd_pow_self _ hn)
      have hd := sub_dvd_pow_sub_pow (X+1 : (ZMod 2)[X]) 1 q
      rw [add_sub_cancel_right, one_pow, CharTwo.sub_eq_add] at hd
      exact hd
    · rw [add_assoc]
      apply dvd_add (dvd_pow_self _ hn)
      simpa only [one_pow, CharTwo.sub_eq_add] using sub_dvd_pow_sub_pow (X : (ZMod 2)[X]) 1 q
  obtain ⟨A, hA⟩ := div
  -- The derivative is nonzero at both endpoints, so neither divides the quotient.
  have hd : derivative (X*(X+1)*A) = (X+1)^(q-1)+X^(q-1) := by
    rw [← hA]
    simp only [derivative_add, derivative_pow, derivative_X, derivative_one,
      ho.natCast_zmod_two, C_1, one_mul, mul_one, add_zero]
  have hc := ends (n := q-1) (by omega)
  rw [← hd, derivative_mul] at hc
  have ha : IsCoprime (X*(X+1)) A :=
    hc.of_add_mul_left_right.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have heq : ((X+1)^p+X^p+1 : (ZMod 2)[X]) = (X*(X+1))^2*A^2 := by
    rw [← mul_pow, ← hA, CharTwo.add_sq, CharTwo.add_sq, one_pow, he, pow_mul, pow_mul]
  rw [heq]
  exact (ha.pow.of_isCoprime_of_dvd_left
    (gcd_dvd_left _ _)).dvd_of_dvd_mul_right (gcd_dvd_right _ _)

end Edge

theorem f_ne (n : ℕ) : f n ≠ 0 := by
  intro z
  have t := degree_formula n
  rw [z, natDegree_zero] at t
  omega

theorem pred_odd {n : ℕ} (hn : 2 ≤ n) (en : Even n) : Odd (n-1) := by
  rw [Nat.even_iff] at en
  rw [Nat.odd_iff]
  omega

theorem cubic : Associated (X*(X+1)*(2*X+1) : ℚ[X]) (f 2) := by
  have eq : X*(X+1)*(2*X+1) = C (6 : ℚ) * f 2 := by
    apply Polynomial.funext
    intro x
    rw [f2]
    simp
    ring
  rw [eq]
  exact associated_unit_mul_left _ _ (isUnit_C.mpr (by norm_num : (6:ℚ) ≠ 0).isUnit)

/-- The residual after removing the three classical roots has good
reduction at 2. In particular its leading coefficient survives. -/
theorem even_residual {n : ℕ} (hn : 2 ≤ n) (en : Even n) :
    ∃ A : ℤ[X], Associated (f n) (f 2 * A.map (Int.castRingHom ℚ)) ∧
      A.map (Int.castRingHom (ZMod 2)) = (X+1)^(n-1)+X^(n-1) ∧
      (A.map (Int.castRingHom (ZMod 2))).natDegree = A.natDegree ∧
      A.map (Int.castRingHom (ZMod 2)) ≠ 0 := by
  obtain ⟨P,hq,ht,hd⟩ := Model.even hn en
  obtain ⟨A,hA,hmod,hdeg⟩ := Strip.residual hn hd
    (cubic.dvd.trans ((lower2 hn en).trans hq.symm.dvd)) ht
  refine ⟨A, ?_, hmod, ?_, ?_⟩
  · apply hq.symm.trans
    rw [hA]
    simpa using cubic.mul_right (A.map (Int.castRingHom ℚ))
  · rw [hmod, hdeg, Difference.degree (pred_odd hn en)]
    omega
  · rw [hmod]
    exact Difference.nonzero (by omega)

/-- A bound for the full rational gcd, including non-coprime indices. -/
theorem even_degree_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (en : Even n) (em : Even m) :
    (gcd (f n) (f m)).natDegree ≤ (n-1).gcd (m-1) + 2 := by
  obtain ⟨P,hp,mp,dp,zp⟩ := even_residual hn en
  obtain ⟨Q,hq,mq,_,_⟩ := even_residual hm em
  have hb := Transfer.gcd_bound (Q := Q) dp zp
  rw [mp, mq] at hb
  have h := hb.trans (Difference.degree_gcd_le _ _)
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hp.gcd hq)), gcd_mul_left]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (normalize_associated (f 2))),
    degree_formula]
  have pos := Nat.gcd_pos_of_pos_left (m-1) (by omega : 0 < n-1)
  omega

theorem even_pair {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (en : Even n) (em : Even m)
    (hc : Nat.Coprime (n-1) (m-1)) : Associated (gcd (f n) (f m)) (f 2) := by
  have bound := even_degree_bound hn hm en em
  rw [hc.gcd_eq_one] at bound
  apply Associated.symm
  apply associated_of_dvd_of_natDegree_le (dvd_gcd (lower2 hn en) (lower2 hm em))
    (gcd_ne_zero_of_left (f_ne n))
  rw [degree_formula]
  exact bound

theorem even_gap {n k : ℕ} (hn : 2 ≤ n) (en : Even n) (hk : 0 < k) :
    Associated (gcd (f n) (f (n+2^k))) (f 2) := by
  have ep : Even (2^k : ℕ) := even_two.pow_of_ne_zero hk.ne'
  apply even_pair hn (hn.trans (Nat.le_add_right _ _)) en (en.add ep)
  rw [show n+2^k-1=n-1+2^k by rw [Nat.add_comm n, Nat.add_sub_assoc (by omega), Nat.add_comm], Nat.coprime_self_add_right]
  exact (pred_odd hn en).coprime_two_right.pow_right _

theorem remove_half {m : ℕ} (hm : 3 ≤ m) (om : Odd m) {G : ℚ[X]}
    (h2 : G ∣ f 2) (hd : G ∣ f m) : G ∣ f 1 := by
  have copr : IsCoprime (X - C (-(1/2) : ℚ)) (f m) := by
    rw [Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C _), dvd_iff_isRoot]
    change (f m).eval (-(1/2) : ℚ) ≠ 0
    rw [f, eval_smul, smul_eq_mul, eval_sub, eval_comp, eval_add, eval_X, eval_one,
      eval_C, show (-(1/2) : ℚ)+1=1/2 by norm_num]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (Half.unequal (by omega) om.add_one))
  rw [f2] at h2
  rw [f1]
  apply dvd_mul_of_dvd_right
  exact (copr.of_isCoprime_of_dvd_right hd).symm.dvd_of_dvd_mul_right
    ((isUnit_C.mpr (by norm_num : (1/3 : ℚ) ≠ 0).isUnit).dvd_mul_left.mp h2)

/-- A finite-field sufficient test for the mixed case. -/
theorem mixed_test {n m : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (en : Even n) (om : Odd m)
    (ht : IsCoprime (((X+1)^(n-1)+X^(n-1)) : (ZMod 2)[X])
      ((X+1)^(m+1)+X^(m+1)+1)) : Associated (gcd (f n) (f m)) (f 1) := by
  obtain ⟨P,hp,mp,dp,zp⟩ := even_residual hn en
  obtain ⟨Q,hq,mq,_⟩ := Model.odd om
  have h := Transfer.coprime (Q := Q) dp zp (by rw [mp, mq]; exact ht)
  have d1 := gcd_dvd_left (f n) (f m)
  have d2 := gcd_dvd_right (f n) (f m)
  refine associated_of_dvd_dvd (remove_half hm om ?_ d2)
    (dvd_gcd (lower1 (by omega)) (lower1 (by omega)))
  exact (h.of_isCoprime_of_dvd_right (d2.trans hq.symm.dvd)).symm.dvd_of_dvd_mul_right
    (d1.trans hp.dvd)

theorem mixed_sparse {n m a b : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (en : Even n) (om : Odd m)
    (hab : b < a) (hs : m+1 = 2^a + 2^b) (hc : Nat.Coprime (n-1) (2^a-2^b)) :
    Associated (gcd (f n) (f m)) (f 1) := by
  apply mixed_test hn hm en om
  rw [hs]
  exact Sparse.mixed (by omega) hab hc

theorem mixed_three {n m b : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (en : Even n) (om : Odd m)
    (hs : m+1 = 3*2^b) : Associated (gcd (f n) (f m)) (f 1) := by
  apply mixed_test hn hm en om
  rw [hs]
  exact Sparse.three (pred_odd hn en)

theorem power_odd {m n k : ℕ} (hm : m+1 = 2^k) (hk : 2 ≤ k) (hm' : 3 ≤ m)
    (om : Odd m) (hn : 3 ≤ n) (on' : Odd n) (hp : (n+1)%4 = 2) :
    Associated (gcd (f m) (f n)) (f 3) := by
  obtain ⟨P,ap,mp,dp⟩ := Model.power hm hk
  obtain ⟨Q,aq,mq,_⟩ := Model.odd on'
  have db : (X*(X+1) : (ZMod 2)[X]).natDegree = 2 := by
    rw [show (X+1 : (ZMod 2)[X]) = X+C 1 by rw [C_1],
      natDegree_X_mul (X_add_C_ne_zero _), natDegree_X_add_C]
  have nz : (X*(X+1) : (ZMod 2)[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [db]; decide)
  have pd : (P.map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree := by
    rw [mp, natDegree_pow, db, dp, hm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have pn : P.map (Int.castRingHom (ZMod 2)) ≠ 0 := by rw [mp]; exact pow_ne_zero _ nz
  have bound := Transfer.gcd_bound (Q := Q) pd pn
  rw [mp, mq, natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (ap.gcd aq))] at bound
  have edge := natDegree_le_of_dvd
    (Edge.odd_bound (N := 2^(k-1)) (p := n+1) (by omega) hp) (pow_ne_zero 2 nz)
  have fm : f m ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [degree_formula]; omega)
  symm
  refine associated_of_dvd_of_natDegree_le (dvd_gcd (lower3 hm' om) (lower3 hn on'))
    (gcd_ne_zero_of_left fm) ?_
  rw [degree_formula]
  apply bound.trans
  simpa only [natDegree_pow, db] using edge

theorem power_even {m n k : ℕ} (hm : m+1 = 2^k) (hk : 2 ≤ k) (hm' : 3 ≤ m)
    (hn : 2 ≤ n) (en : Even n) :
    Associated (gcd (f m) (f n)) (f 1) := by
  obtain ⟨P,ap,mp,dp⟩ := Model.power hm hk
  obtain ⟨Q,aq,mq,_⟩ := Model.even hn en
  have db : (X*(X+1) : (ZMod 2)[X]).natDegree = 2 := by
    rw [show (X+1 : (ZMod 2)[X]) = X+C 1 by rw [C_1],
      natDegree_X_mul (X_add_C_ne_zero _), natDegree_X_add_C]
  have nz : (X*(X+1) : (ZMod 2)[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [db]; decide)
  have pd : (P.map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree := by
    rw [mp, natDegree_pow, db, dp, hm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have pn : P.map (Int.castRingHom (ZMod 2)) ≠ 0 := by rw [mp]; exact pow_ne_zero _ nz
  have bound := Transfer.gcd_bound (Q := Q) pd pn
  rw [mp, mq, natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (ap.gcd aq))] at bound
  have edge := natDegree_le_of_dvd
    (Edge.even_bound (N := 2^(k-1)) (n := n-1) (by omega)) nz
  have fm : f m ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [degree_formula]; omega)
  symm
  refine associated_of_dvd_of_natDegree_le (dvd_gcd (lower1 (by omega)) (lower1 (by omega)))
    (gcd_ne_zero_of_left fm) ?_
  rw [degree_formula]
  apply bound.trans
  simpa only [db] using edge

theorem finish_even (h : H1) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (lt : n < m) (en : Even n) (em : Even m) : gcd (f n) (f m) ∣ f 2 := by
  by_cases hc : Nat.Coprime (n-1) (m-1)
  · exact (even_pair hn hm en em hc).dvd
  have gt : 1 < (n-1).gcd (m-1) := by
    have pos := Nat.gcd_pos_of_pos_left (m-1) (by omega : 0 < n-1)
    change (n-1).gcd (m-1) ≠ 1 at hc
    omega
  have bd := even_degree_bound hn hm en em
  have small : ¬ 4 ≤ (gcd (f n) (f m)).natDegree :=
    fun ht => h n m hn lt en em gt _ ht bd (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  exact (associated_of_dvd_of_natDegree_le (dvd_gcd (lower2 hn en) (lower2 hm em))
    (gcd_ne_zero_of_left (f_ne n)) (by rw [degree_formula]; omega)).symm.dvd

theorem finish_odd (h : H2) {n m : ℕ} (hn : 1 < n) (lt : n < m)
    (on' : Odd n) (om : Odd m) : gcd (f n) (f m) ∣ f 3 := by
  have pn := Nat.odd_iff.mp on'
  by_cases small : n = 3
  · rw [small]; exact gcd_dvd_left _ _
  by_cases a : ∀ k : ℕ, 2 ≤ k → n+1 = 2^k → (m+1)%4 ≠ 2
  · by_cases b : ∀ k : ℕ, 2 ≤ k → m+1 = 2^k → (n+1)%4 ≠ 2
    · exact h n m (by omega) lt on' om a b
    push Not at b
    obtain ⟨k,hk,pow,mod⟩ := b
    rw [gcd_comm]
    exact (power_odd pow hk (by omega) om (by omega) on' mod).dvd
  push Not at a
  obtain ⟨k,hk,pow,mod⟩ := a
  exact (power_odd pow hk (by omega) on' (by omega) om mod).dvd

theorem finish_mixed (h : H3) {n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (en : Even n) (om : Odd m) (ex : ¬ (n = 10 ∧ m = 9)) : gcd (f n) (f m) ∣ f 1 := by
  have pm := Nat.odd_iff.mp om
  have pn := Nat.even_iff.mp en
  by_cases two : n = 2
  · rw [two]
    exact remove_half (by omega) om (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  by_cases pow : ∀ k : ℕ, 2 ≤ k → m+1 ≠ 2^k
  · have ne := pow 2 le_rfl
    by_cases test : IsCoprime (((X+1)^(n-1)+X^(n-1)) : (ZMod 2)[X])
        ((X+1)^(m+1)+X^(m+1)+1)
    · exact (mixed_test hn (by omega) en om test).dvd
    exact h n m (by omega) (by omega) en om ex pow test
  push Not at pow
  obtain ⟨k,hk,eq⟩ := pow
  rw [gcd_comm]
  exact (power_even eq hk (by omega) hn en).dvd

theorem main : H1 → H2 → H3 → OMA.R_mse_5049175_R1.H2 := by
  intro h1 h2 h3 n m hn hm hne ex1 ex2
  split_ifs with odd even
  · rcases lt_or_gt_of_ne hne with lt|lt
    · exact finish_odd h2 hn lt odd.1 odd.2
    · rw [gcd_comm]
      exact finish_odd h2 hm lt odd.2 odd.1
  · rcases lt_or_gt_of_ne hne with lt|lt
    · exact finish_even h1 hn hm lt even.1 even.2
    · rw [gcd_comm]
      exact finish_even h1 hm hn lt even.2 even.1
  · rcases Nat.even_or_odd n with en|on'
    · have om := Nat.not_even_iff_odd.mp (fun em => even ⟨en,em⟩)
      exact finish_mixed h3 hn hm en om ex2
    · have em := Nat.not_odd_iff_even.mp (fun om => odd ⟨on',om⟩)
      rw [gcd_comm]
      exact finish_mixed h3 hm hn em on' (fun eq => ex1 eq.symm)

end OMA.R_mse_5049175_R1_H2_R3
