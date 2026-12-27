import OMAStatements.S_apn_degree_n
import Mathlib

/-!
# Structural reduction for algebraic degree n of APN functions

Source: https://eprint.iacr.org/2016/143
Problem: https://lefttosolve.com/cs/p/apn-degree-n

For `F : 𝔽₂ⁿ → 𝔽₂ⁿ`, we prove unconditionally:
1. **Exact ANF top-degree criterion (`hasAlgDegreeN_iff_sum_ne_zero`)**:
   `HasAlgDegreeN F ↔ (∑ x, F x) ≠ 0`, proved in both directions via monomial
   cancellation and explicit algebraic normal form interpolation.
2. **Sidon / 2-plane characterization (`isAPN_iff_four_sum_ne_zero`)**:
   `IsAPN F` (`card ≤ 2`) is equivalent to `F x + F y + F z + F (x + y + z) ≠ 0`
   for all pairwise distinct `x, y, z`.
3. **Complete proof for `n = 3` (`sum_eq_zero_of_isAPN_three`, `no_deg_n_three`)**:
   Every APN function on `𝔽₂³` satisfies `∑ x, F x = 0` (via a bijection between
   the seven 2-dimensional subspaces and `𝔽₂³ \ {0}`), hence `¬ HasAlgDegreeN F`.
4. **Walsh parity and plateaued obstruction (`walsh_mod_four_of_dot_sum_eq_one`,
   `not_hasAlgDegreeN_of_isPlateaued`)**: For `n ≥ 2` and every `b` with
   `b ⬝ᵥ (∑ x, F x) = 1`, every Walsh coefficient `W_F(a, b)` satisfies
   `4 ∣ W_F(a, b) - 2` (in particular never `0` and never divisible by `4`).
   Combined with Parseval's identity, no plateaued function on `𝔽₂ⁿ` (`n ≥ 3`)
   has algebraic degree `n` (even without the APN hypothesis).

This reduces `apn-degree-n` equivalently (with converse `necessary` proved) to
two disjoint open hypotheses for normalized APN functions (`F 0 = 0`) carrying
the `4 ∣ W_F(a, b) - 2` Walsh-parity constraint:
- `H1`: even dimensions `n ≥ 4`.
- `H2`: odd dimensions `n ≥ 5`.
-/

namespace OMA.R_apn_degree_n_R1

open OMA.S_apn_degree_n Finset

/-! ### Section 1: Basic arithmetic and character orthogonality on `𝔽₂ⁿ` -/

lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (zmod2_eq_zero_or_one z).resolve_left hz

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

lemma add_self_vec {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma add_cancel_left_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, add_self_vec, zero_add]

lemma add_cancel_right_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, add_self_vec, add_zero]

lemma add_eq_zero_iff_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [add_self_vec, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact add_self_vec x

lemma card_vec (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp

lemma dot_comm {n : ℕ} (a b : Fin n → ZMod 2) : dotProduct a b = dotProduct b a :=
  dotProduct_comm a b

lemma dot_zero_left {n : ℕ} (b : Fin n → ZMod 2) : dotProduct 0 b = 0 :=
  zero_dotProduct b

lemma dot_zero_right {n : ℕ} (a : Fin n → ZMod 2) : dotProduct a 0 = 0 :=
  dotProduct_zero a

lemma dot_add_left {n : ℕ} (a₁ a₂ b : Fin n → ZMod 2) :
    dotProduct (a₁ + a₂) b = dotProduct a₁ b + dotProduct a₂ b :=
  add_dotProduct a₁ a₂ b

lemma dot_add_right {n : ℕ} (a b₁ b₂ : Fin n → ZMod 2) :
    dotProduct a (b₁ + b₂) = dotProduct a b₁ + dotProduct a b₂ :=
  dotProduct_add a b₁ b₂

lemma chi_zero : (-1 : ℤ) ^ (0 : ZMod 2).val = 1 := by decide

lemma chi_one : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide

lemma chi_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  fin_cases x <;> fin_cases y <;> decide

lemma exists_dot_eq_one {n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    ∃ e : Fin n → ZMod 2, dotProduct e x = 1 := by
  have hne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨i, hi⟩
  have hxi : x i = 1 := zmod2_eq_one_of_ne_zero hi
  refine ⟨Pi.single i (1 : ZMod 2), ?_⟩
  rw [dotProduct, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same, hxi]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

lemma sum_chi_dot {n : ℕ} (x : Fin n → ZMod 2) :
    (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) =
      if x = 0 then (2 ^ n : ℤ) else 0 := by
  split_ifs with hx
  · subst hx
    simp
  · rcases exists_dot_eq_one hx with ⟨e, he⟩
    have hshift :
        (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) =
        ∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct (a + e) x).val := by
      exact (Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)).symm
    have hneg :
        (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct (a + e) x).val) =
        -(∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x).val) := by
      rw [← Finset.sum_neg_distrib]
      congr 1
      funext a
      rw [dot_add_left, he, chi_add, chi_one]
      ring
    linarith

lemma card_hyperplane {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ZMod 2} (hδ : δ ≠ 0) :
    (Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)).card = 2 ^ (n - 1) := by
  rcases exists_dot_eq_one hδ with ⟨e, he⟩
  let S0 := Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
  let S1 := Finset.univ.filter (fun b : Fin n → ZMod 2 => ¬ dotProduct b δ = 0)
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun b _ => b + e) ?_ ?_ ?_
    · intro b hb
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [dot_add_left, hb, he, zero_add]
      decide
    · intro b₁ _ b₂ _ h
      have := congrArg (fun u => u + e) h
      simpa [add_cancel_right_vec] using this
    · intro b hb
      refine ⟨b + e, ?_, add_cancel_right_vec b e⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hb1 : dotProduct b δ = 1 := zmod2_eq_one_of_ne_zero hb
      rw [dot_add_left, hb1, he]
      decide
  have hunion : S0.card + S1.card = 2 ^ n := by
    have h := card_filter_add_not (Finset.univ : Finset (Fin n → ZMod 2))
      (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
    rw [Finset.card_univ, card_vec] at h
    exact h
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  change S0.card = 2 ^ (n - 1)
  omega

lemma card_hyperplane_ne {n : ℕ} (hn : 1 ≤ n) {δ : Fin n → ZMod 2} (hδ : δ ≠ 0) :
    (Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 1)).card = 2 ^ (n - 1) := by
  have heq : Finset.univ.filter (fun b : Fin n → ZMod 2 => dotProduct b δ = 1) =
      Finset.univ.filter (fun b : Fin n → ZMod 2 => ¬ dotProduct b δ = 0) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (dotProduct b δ) with h | h <;> rw [h] <;> decide
  rw [heq]
  have htot := card_filter_add_not (Finset.univ : Finset (Fin n → ZMod 2))
    (fun b : Fin n → ZMod 2 => dotProduct b δ = 0)
  have h0 := card_hyperplane hn hδ
  rw [Finset.card_univ, card_vec] at htot
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  omega

lemma sum_id_vec {n : ℕ} (hn : 2 ≤ n) : (∑ x : Fin n → ZMod 2, x) = 0 := by
  funext i
  rw [Finset.sum_apply]
  let ei : Fin n → ZMod 2 := Pi.single i (1 : ZMod 2)
  let S1 := Finset.univ.filter (fun y : Fin n → ZMod 2 => y i = 1)
  have hcard1 : S1.card = 2 ^ (n - 1) := by
    have hdot : S1 = Finset.univ.filter (fun y : Fin n → ZMod 2 => dotProduct y ei = 1) := by
      ext y
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      have hd : dotProduct y ei = y i := by
        rw [dotProduct, Finset.sum_eq_single i]
        · simp [ei, Pi.single_eq_same]
        · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hd]
    rw [hdot]
    have hei : ei ≠ 0 := by
      intro h
      have := congrFun h i
      simp [ei, Pi.single_eq_same] at this
    exact card_hyperplane_ne (by omega) hei
  have hsum1 : (∑ y : Fin n → ZMod 2, y i) = ∑ _y ∈ S1, (1 : ZMod 2) := by
    symm
    rw [Finset.sum_filter]
    congr 1; funext y
    rcases zmod2_eq_zero_or_one (y i) with h | h <;> simp [h]
  rw [hsum1, Finset.sum_const, hcard1]
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have hk2 : k = n - 2 := by omega
    rw [hk, hk2, pow_succ, mul_comm]
  rw [hpow, mul_nsmul, two_nsmul]
  change (2 ^ (n - 2)) • ((1 : ZMod 2) + 1) = 0
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2, smul_zero]

/-! ### Section 2: Exact ANF top-degree criterion (`HasAlgDegreeN F ↔ ∑ x, F x ≠ 0`) -/

lemma sum_prod_pow_monomial {n : ℕ} (m : Fin n →₀ ℕ) (hm : ∀ j : Fin n, m j ≤ 1) :
    (∑ x : Fin n → ZMod 2, ∏ j : Fin n, (x j) ^ (m j)) =
      if ∀ j : Fin n, m j = 1 then (1 : ZMod 2) else 0 := by
  by_cases hall : ∀ j : Fin n, m j = 1
  · rw [if_pos hall]
    have hprod : ∀ x : Fin n → ZMod 2, (∏ j : Fin n, (x j) ^ (m j)) = ∏ j : Fin n, x j := by
      intro x; congr 1; funext j; rw [hall j, pow_one]
    simp_rw [hprod]
    rw [Finset.sum_eq_single (fun _ : Fin n => (1 : ZMod 2))]
    · simp
    · intro x _ hx
      have hex : ∃ j : Fin n, x j ≠ 1 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      rcases hex with ⟨j, hj⟩
      have hj0 : x j = 0 := (zmod2_eq_zero_or_one (x j)).resolve_right hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj0
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hall]
    push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    have hm0 : m j₀ = 0 := by have := hm j₀; omega
    let e : Fin n → ZMod 2 := Pi.single j₀ (1 : ZMod 2)
    let S0 := Finset.univ.filter (fun x : Fin n → ZMod 2 => x j₀ = 0)
    let S1 := Finset.univ.filter (fun x : Fin n → ZMod 2 => x j₀ = 1)
    have hunion : (Finset.univ : Finset (Fin n → ZMod 2)) = S0 ∪ S1 := by
      ext x
      simp only [S0, S1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact zmod2_eq_zero_or_one (x j₀)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1
      exact absurd e1 (by decide)
    have hinv : ∀ x : Fin n → ZMod 2,
        (∏ j : Fin n, ((x + e) j) ^ (m j)) = ∏ j : Fin n, (x j) ^ (m j) := by
      intro x
      congr 1; funext j
      by_cases hjj : j = j₀
      · subst hjj; simp [hm0]
      · simp [e, Pi.single_eq_of_ne hjj]
    have hsum_eq : (∑ x ∈ S0, ∏ j : Fin n, (x j) ^ (m j)) =
        ∑ x ∈ S1, ∏ j : Fin n, (x j) ^ (m j) := by
      refine Finset.sum_bij (fun x _ => x + e) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp [e, Pi.single_eq_same, hx]
      · intro x₁ _ x₂ _ h
        have := congrArg (fun u => u + e) h
        simpa [add_cancel_right_vec] using this
      · intro x hx
        refine ⟨x + e, ?_, add_cancel_right_vec x e⟩
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp [e, Pi.single_eq_same, hx]
        decide
      · intro x _
        exact (hinv x).symm
    rw [hunion, Finset.sum_union hdisj, ← hsum_eq]
    exact CharTwo.add_self_eq_zero _

lemma sum_eval_eq_coeff_top {n : ℕ} (P : MvPolynomial (Fin n) (ZMod 2))
    (hdeg1 : ∀ m ∈ P.support, ∀ j : Fin n, m j ≤ 1) :
    (∑ x : Fin n → ZMod 2, MvPolynomial.eval x P) =
      MvPolynomial.coeff (∑ j : Fin n, Finsupp.single j 1) P := by
  let m₁ : Fin n →₀ ℕ := ∑ j : Fin n, Finsupp.single j 1
  have hm₁ : ∀ j : Fin n, m₁ j = 1 := by
    intro j
    dsimp only [m₁]
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have heq_m₁ : ∀ m : Fin n →₀ ℕ, (∀ j : Fin n, m j = 1) ↔ m = m₁ := by
    intro m
    constructor
    · intro h; ext j; rw [h j, hm₁ j]
    · rintro rfl j; exact hm₁ j
  have hexp : ∀ x : Fin n → ZMod 2, MvPolynomial.eval x P =
      ∑ m ∈ P.support, MvPolynomial.coeff m P * ∏ j : Fin n, (x j) ^ (m j) := by
    intro x
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [MvPolynomial.eval_monomial]
    congr 1
    exact Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ P.support,
      (∑ x : Fin n → ZMod 2, MvPolynomial.coeff m P * ∏ j : Fin n, (x j) ^ (m j)) =
        if m = m₁ then MvPolynomial.coeff m P else 0 := by
    intro m hm
    rw [← Finset.mul_sum, sum_prod_pow_monomial m (hdeg1 m hm)]
    by_cases h : m = m₁
    · rw [if_pos ((heq_m₁ m).mpr h), if_pos h, mul_one]
    · rw [if_neg (mt (heq_m₁ m).mp h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : m₁ ∈ P.support
  · rw [Finset.sum_eq_single m₁]
    · simp [m₁]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd hmem h
  · have hzero : (∑ m ∈ P.support, if m = m₁ then MvPolynomial.coeff m P else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro m hm
      have hne : m ≠ m₁ := fun h => hmem (h ▸ hm)
      simp [hne]
    rw [hzero, (MvPolynomial.notMem_support_iff.mp hmem).symm]

lemma support_prod_linear {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ZMod 2) :
    ∀ m ∈ (∏ j ∈ S, (MvPolynomial.X j + MvPolynomial.C (c j))).support,
      (∀ j ∈ S, m j ≤ 1) ∧ (∀ j ∉ S, m j = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    simp only [Finset.prod_empty] at hm
    have hm0 : m = 0 := by
      by_contra hne
      have hc : MvPolynomial.coeff m (1 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
        rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)]
      exact MvPolynomial.mem_support_iff.mp hm hc
    subst hm0
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl⟩
  | @insert k S hk ih =>
    intro m hm
    rw [Finset.prod_insert hk] at hm
    have hmul := MvPolynomial.support_mul _ _ hm
    rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have hm₂_spec := ih m₂ hm₂
    have hm₁_or : m₁ = Finsupp.single k 1 ∨ m₁ = 0 := by
      have hadd := MvPolynomial.support_add hm₁
      rcases Finset.mem_union.mp hadd with hX | hC
      · left
        have hsupX : (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod 2)).support = {Finsupp.single k 1} :=
          MvPolynomial.support_X
        rw [hsupX, Finset.mem_singleton] at hX
        exact hX
      · right
        by_contra hne
        have hc : MvPolynomial.coeff m₁ (MvPolynomial.C (c k) : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
          rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)]
        exact MvPolynomial.mem_support_iff.mp hC hc
    constructor
    · intro j hj
      rw [Finsupp.add_apply]
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · have h2k : m₂ j = 0 := hm₂_spec.2 j hk
        rcases hm₁_or with rfl | rfl
        · simp [h2k]
        · simp [h2k]
      · have hjk : j ≠ k := fun h => hk (h ▸ hjS)
        have h2j : m₂ j ≤ 1 := hm₂_spec.1 j hjS
        rcases hm₁_or with rfl | rfl
        · simp [hjk, h2j]
        · simp [h2j]
    · intro j hj
      rw [Finsupp.add_apply]
      have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self k S)
      have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
      have h2j : m₂ j = 0 := hm₂_spec.2 j hjS
      rcases hm₁_or with rfl | rfl
      · simp [hjk, h2j]
      · simp [h2j]

/-- Exact ANF top-degree criterion: `F : 𝔽₂ⁿ → 𝔽₂ⁿ` has algebraic degree `n` iff `∑ x, F x ≠ 0`. -/
theorem hasAlgDegreeN_iff_sum_ne_zero {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    HasAlgDegreeN F ↔ (∑ x : Fin n → ZMod 2, F x) ≠ 0 := by
  let m₁ : Fin n →₀ ℕ := ∑ j : Fin n, Finsupp.single j 1
  have hm₁ : ∀ j : Fin n, m₁ j = 1 := by
    intro j
    dsimp only [m₁]
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  constructor
  · rintro ⟨i, P, heval, hdeg1, htot⟩
    have hn_pos : 0 < n := Fin.pos i
    have hne_supp : P.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : P.totalDegree = 0 := by simp [MvPolynomial.totalDegree, h]
      omega
    rcases Finset.exists_mem_eq_sup P.support hne_supp (fun s => s.sum fun _ e => e) with ⟨m, hm, hmeq⟩
    have hmsum : (∑ j : Fin n, m j) = n := by
      have h1 : m.sum (fun _ e => e) = ∑ j : Fin n, m j :=
        Finsupp.sum_fintype m _ (fun _ => rfl)
      rw [← h1, ← hmeq]
      exact htot
    have hm_all : ∀ j : Fin n, m j = 1 := by
      have hsum_eq : (∑ j : Fin n, m j) = ∑ _j : Fin n, (1 : ℕ) := by
        rw [hmsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      intro j
      exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hdeg1 m hm k)).mp hsum_eq j (Finset.mem_univ j)
    have hm_eq : m = m₁ := by ext j; rw [hm_all j, hm₁ j]
    have hm₁_mem : m₁ ∈ P.support := hm_eq ▸ hm
    have hcoeff : MvPolynomial.coeff m₁ P ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁_mem
    have hsum_i : (∑ x : Fin n → ZMod 2, F x) i ≠ 0 := by
      rw [Finset.sum_apply]
      have hfeq : (∑ x : Fin n → ZMod 2, F x i) = ∑ x : Fin n → ZMod 2, MvPolynomial.eval x P := by
        congr 1; funext x; exact (heval x).symm
      rw [hfeq, sum_eval_eq_coeff_top P hdeg1]
      exact hcoeff
    intro hzero
    exact hsum_i (by rw [hzero]; rfl)
  · intro hsum
    have hex : ∃ i : Fin n, (∑ x : Fin n → ZMod 2, F x) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hsum (funext h)
    rcases hex with ⟨i, hi⟩
    rw [Finset.sum_apply] at hi
    let P : MvPolynomial (Fin n) (ZMod 2) :=
      ∑ x : Fin n → ZMod 2,
        MvPolynomial.C (F x i) * ∏ j : Fin n, (MvPolynomial.X j + MvPolynomial.C (x j + 1))
    have heval : ∀ y : Fin n → ZMod 2, MvPolynomial.eval y P = F y i := by
      intro y
      dsimp only [P]
      rw [map_sum]
      rw [Finset.sum_eq_single y]
      · rw [map_mul, MvPolynomial.eval_C, map_prod]
        have h1 : (∏ j : Fin n, MvPolynomial.eval y (MvPolynomial.X j + MvPolynomial.C (y j + 1))) = 1 := by
          refine Finset.prod_eq_one ?_
          intro j _
          rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, ← add_assoc,
            CharTwo.add_self_eq_zero, zero_add]
        rw [h1, mul_one]
      · intro x _ hxy
        rw [map_mul, MvPolynomial.eval_C, map_prod]
        have hdiff : ∃ j : Fin n, y j ≠ x j := by
          by_contra h; push Not at h; exact hxy (funext h).symm
        rcases hdiff with ⟨j, hj⟩
        have hprod0 : (∏ k : Fin n, MvPolynomial.eval y (MvPolynomial.X k + MvPolynomial.C (x k + 1))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
          rcases zmod2_eq_zero_or_one (y j) with hy | hy <;>
          rcases zmod2_eq_zero_or_one (x j) with hx | hx
          · exact absurd (hy.trans hx.symm) hj
          · rw [hy, hx]; decide
          · rw [hy, hx]; decide
          · exact absurd (hy.trans hx.symm) hj
        rw [hprod0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hdeg1 : ∀ m ∈ P.support, ∀ j : Fin n, m j ≤ 1 := by
      classical
      intro m hm j
      have hsup := MvPolynomial.support_sum hm
      rcases Finset.mem_biUnion.mp hsup with ⟨x, _, hmx⟩
      have hterm : m ∈ (∏ k : Fin n, (MvPolynomial.X k + MvPolynomial.C (x k + 1))).support := by
        by_contra hnot
        have hc0 := MvPolynomial.notMem_support_iff.mp hnot
        have hmc : MvPolynomial.coeff m
            (MvPolynomial.C (F x i) * ∏ k : Fin n, (MvPolynomial.X k + MvPolynomial.C (x k + 1))) = 0 := by
          rw [MvPolynomial.coeff_C_mul, hc0, mul_zero]
        exact MvPolynomial.mem_support_iff.mp hmx hmc
      exact (support_prod_linear Finset.univ (fun k => x k + 1) m hterm).1 j (Finset.mem_univ j)
    have htot : P.totalDegree = n := by
      have hle : P.totalDegree ≤ n := by
        unfold MvPolynomial.totalDegree
        refine Finset.sup_le ?_
        intro m hm
        have h1 : m.sum (fun _ e => e) = ∑ j : Fin n, m j :=
          Finsupp.sum_fintype m _ (fun _ => rfl)
        rw [h1]
        calc ∑ j : Fin n, m j ≤ ∑ _j : Fin n, (1 : ℕ) :=
              Finset.sum_le_sum (fun j _ => hdeg1 m hm j)
          _ = n := by simp
      have hge : n ≤ P.totalDegree := by
        have hcoeff : MvPolynomial.coeff m₁ P ≠ 0 := by
          rw [← sum_eval_eq_coeff_top P hdeg1]
          have hfeq : (∑ x : Fin n → ZMod 2, MvPolynomial.eval x P) = ∑ x : Fin n → ZMod 2, F x i := by
            congr 1; funext x; exact heval x
          rw [hfeq]
          exact hi
        have hm₁_mem : m₁ ∈ P.support := MvPolynomial.mem_support_iff.mpr hcoeff
        have hm₁_sum : m₁.sum (fun _ e => e) = n := by
          rw [Finsupp.sum_fintype m₁ _ (fun _ => rfl)]
          simp [hm₁]
        calc n = m₁.sum (fun _ e => e) := hm₁_sum.symm
          _ ≤ P.totalDegree := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm₁_mem
      omega
    exact ⟨i, P, heval, hdeg1, htot⟩

/-! ### Section 3: Sidon / 2-plane characterization and complete proof for `n = 3` -/

lemma isAPN_iff_four_sum_ne_zero {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsAPN F ↔ ∀ x y z : Fin n → ZMod 2, x ≠ y → x ≠ z → y ≠ z →
      F x + F y + F z + F (x + y + z) ≠ 0 := by
  constructor
  · intro hF x y z hxy hxz hyz hsum
    let a : Fin n → ZMod 2 := x + y
    let b : Fin n → ZMod 2 := F x + F y
    have ha : a ≠ 0 := fun h => hxy ((add_eq_zero_iff_vec x y).mp h)
    let w : Fin n → ZMod 2 := x + y + z
    let S := Finset.univ.filter (fun u : Fin n → ZMod 2 => F u + F (u + a) = b)
    have hxS : x ∈ S := by simp [S, a, b, add_cancel_left_vec]
    have hyS : y ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      have hya : y + (x + y) = x := by rw [add_comm x y, add_cancel_left_vec]
      rw [hya, add_comm]
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      have hza : z + (x + y) = w := by simp [w, add_comm]
      rw [hza]
      have h1 : (F x + F y) + (F z + F w) = 0 := by simpa [w, add_assoc] using hsum
      exact ((add_eq_zero_iff_vec (F x + F y) (F z + F w)).mp h1).symm
    have hwS : w ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      have hwa : w + a = z := by
        simp only [w, a]
        rw [add_comm (x + y) z, add_assoc, add_self_vec, add_zero]
      rw [hwa, add_comm]
      have h1 : (F x + F y) + (F z + F w) = 0 := by simpa [w, add_assoc] using hsum
      exact ((add_eq_zero_iff_vec (F x + F y) (F z + F w)).mp h1).symm
    have hxw : x ≠ w := by
      intro h
      have h' := congrArg (fun u => x + u) h
      rw [add_self_vec] at h'
      have h'' : x + w = y + z := by simp only [w]; rw [add_assoc, add_cancel_left_vec]
      rw [h''] at h'
      exact hyz ((add_eq_zero_iff_vec y z).mp h'.symm)
    have hyw : y ≠ w := by
      intro h
      have h' := congrArg (fun u => y + u) h
      rw [add_self_vec] at h'
      have h'' : y + w = x + z := by
        simp only [w]; rw [add_comm x y, add_assoc, add_cancel_left_vec]
      rw [h''] at h'
      exact hxz ((add_eq_zero_iff_vec x z).mp h'.symm)
    have hzw : z ≠ w := by
      intro h
      have h' := congrArg (fun u => u + z) h
      rw [add_self_vec] at h'
      have h'' : w + z = x + y := by simp only [w, add_cancel_right_vec]
      rw [h''] at h'
      exact hxy ((add_eq_zero_iff_vec x y).mp h'.symm)
    have hsub : ({x, y, z, w} : Finset (Fin n → ZMod 2)) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({x, y, z, w} : Finset (Fin n → ZMod 2)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzw]
      · simp [hyz, hyw]
      · simp [hxy, hxz, hxw]
    have hle := Finset.card_le_card hsub
    rw [hcard4] at hle
    have hF_ab : S.card ≤ 2 := hF a b ha
    omega
  · intro hfour a b ha
    let S := Finset.univ.filter (fun u : Fin n → ZMod 2 => F u + F (u + a) = b)
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x, hx⟩
      have hx_eq : F x + F (x + a) = b := (Finset.mem_filter.mp hx).2
      have hSeq : S = {x, x + a} := by
        ext z
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hz
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hzx, hzxa⟩
          have hxxa : x ≠ x + a := by
            intro h
            have := congrArg (fun u => x + u) h
            rw [add_self_vec, add_cancel_left_vec] at this
            exact ha this.symm
          have hsum := hfour x (x + a) z hxxa hzx.symm (Ne.symm hzxa)
          have hxyz : x + (x + a) + z = z + a := by rw [add_cancel_left_vec, add_comm]
          rw [hxyz] at hsum
          have : F x + F (x + a) + F z + F (z + a) = 0 := by
            rw [add_assoc (F x + F (x + a)), hx_eq, hz, add_self_vec]
          exact hsum this
        · rintro (rfl | rfl)
          · exact hx_eq
          · rw [add_cancel_right_vec, add_comm]; exact hx_eq
      change S.card ≤ 2
      rw [hSeq, Finset.card_pair]
      intro h
      have := congrArg (fun u => x + u) h
      rw [add_self_vec, add_cancel_left_vec] at this
      exact ha this.symm
    · change S.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega

lemma isAPN_add_const {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : IsAPN F)
    (c : Fin n → ZMod 2) : IsAPN (fun x => F x + c) := by
  rw [isAPN_iff_four_sum_ne_zero] at hF ⊢
  intro x y z hxy hxz hyz
  have hval :
      (F x + c) + (F y + c) + (F z + c) + (F (x + y + z) + c) =
        F x + F y + F z + F (x + y + z) := by
    calc (F x + c) + (F y + c) + (F z + c) + (F (x + y + z) + c)
        = (F x + F y + F z + F (x + y + z)) + ((c + c) + (c + c)) := by abel
      _ = F x + F y + F z + F (x + y + z) := by simp [add_self_vec]
  rw [hval]
  exact hF x y z hxy hxz hyz

lemma sum_symmDiff_vec {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (A B : Finset (Fin n → ZMod 2)) :
    (∑ x ∈ A, F x) + (∑ x ∈ B, F x) = ∑ x ∈ symmDiff A B, F x := by
  have hA : ∑ x ∈ A, F x = (∑ x ∈ A \ B, F x) + (∑ x ∈ A ∩ B, F x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ x ∈ B, F x = (∑ x ∈ B \ A, F x) + (∑ x ∈ A ∩ B, F x) := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hSD : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hA, hB, hSD, Finset.sum_union hdisj]
  calc (∑ x ∈ A \ B, F x) + (∑ x ∈ A ∩ B, F x) + ((∑ x ∈ B \ A, F x) + (∑ x ∈ A ∩ B, F x))
      = ((∑ x ∈ A \ B, F x) + (∑ x ∈ B \ A, F x)) +
          ((∑ x ∈ A ∩ B, F x) + (∑ x ∈ A ∩ B, F x)) := by abel
    _ = (∑ x ∈ A \ B, F x) + (∑ x ∈ B \ A, F x) := by rw [add_self_vec, add_zero]

lemma plane_of_hyperplane_three {u : Fin 3 → ZMod 2} (hu : u ≠ 0) :
    ∃ a b : Fin 3 → ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0) = {0, a, b, a + b} := by
  let W := Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0)
  have hcard : W.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hu
    have heq : W = Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct x u = 0) := by
      ext x; simp [W, dot_comm]
    rw [heq, h]; norm_num
  have h0 : (0 : Fin 3 → ZMod 2) ∈ W := by simp [W]
  have ha_ex : (W.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0, hcard]; omega
  rcases ha_ex with ⟨a, ha⟩
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have haW : a ∈ W := (Finset.mem_erase.mp ha).2
  have hb_ex : ((W.erase 0).erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem h0, hcard]; omega
  rcases hb_ex with ⟨b, hb⟩
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hb' : b ∈ W.erase 0 := (Finset.mem_erase.mp hb).2
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb').1
  have hbW : b ∈ W := (Finset.mem_erase.mp hb').2
  have habW : a + b ∈ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at haW hbW ⊢
    rw [dot_add_right, haW, hbW, zero_add]
  have hab0 : a + b ≠ 0 := fun h => hba.symm ((add_eq_zero_iff_vec a b).mp h)
  have haba : a + b ≠ a := by
    intro h
    have := congrArg (fun v => a + v) h
    rw [add_cancel_left_vec, add_self_vec] at this
    exact hb0 this
  have habb : a + b ≠ b := by
    intro h
    have := congrArg (fun v => v + b) h
    rw [add_cancel_right_vec, add_self_vec] at this
    exact ha0 this
  refine ⟨a, b, ha0, hb0, hba.symm, ?_⟩
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
    · simp [habb.symm]
    · simp [hba.symm, haba.symm]
    · simp [ha0.symm, hb0.symm, hab0.symm]

lemma plane_of_symmDiff_three {u v : Fin 3 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ x y z : Fin 3 → ZMod 2, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      symmDiff (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct u w = 0))
               (Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct v w = 0)) =
        {x, y, z, x + y + z} := by
  let Wu := Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct u w = 0)
  let Wv := Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct v w = 0)
  have hcu : Wu.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hu
    have heq : Wu = Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct w u = 0) := by
      ext w; simp [Wu, dot_comm]
    rw [heq, h]; norm_num
  have hcv : Wv.card = 4 := by
    have h := card_hyperplane (by decide : 1 ≤ 3) hv
    have heq : Wv = Finset.univ.filter (fun w : Fin 3 → ZMod 2 => dotProduct w v = 0) := by
      ext w; simp [Wv, dot_comm]
    rw [heq, h]; norm_num
  have hne_W : Wu ≠ Wv := by
    intro heq
    have huv0 : u + v ≠ 0 := fun h => huv ((add_eq_zero_iff_vec u v).mp h)
    rcases exists_dot_eq_one huv0 with ⟨e, he⟩
    rw [dot_comm, dot_add_left] at he
    have hmem : e ∈ Wu ↔ e ∈ Wv := by rw [heq]
    simp only [Wu, Wv, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases zmod2_eq_zero_or_one (dotProduct u e) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (dotProduct v e) with h2 | h2
    · rw [h1, h2] at he; exact absurd he (by decide)
    · have h2' := hmem.mp h1; rw [h2'] at h2; exact absurd h2 (by decide)
    · have h1' := hmem.mpr h2; rw [h1'] at h1; exact absurd h1 (by decide)
    · rw [h1, h2] at he; exact absurd he (by decide)
  have hb_ex : (Wu \ Wv).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne_W (Finset.eq_of_subset_of_card_le h (by omega))
  have hc_ex : (Wv \ Wu).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne_W (Finset.eq_of_subset_of_card_le h (by omega)).symm
  rcases hb_ex with ⟨b, hb⟩
  rcases hc_ex with ⟨c, hc⟩
  have hbu : dotProduct u b = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
  have hbv : dotProduct v b = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h0⟩)
  have hcv_eq : dotProduct v c = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
  have hcu_eq : dotProduct u c = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩)
  have hbij_u : (Wu ∩ Wv).card = (Wu \ Wv).card := by
    refine Finset.card_bij (fun w _ => w + b) ?_ ?_ ?_
    · intro w hw
      have hwu := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
      have hwv := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hwu, hbu, zero_add]
      · intro hmem
        have h0 := (Finset.mem_filter.mp hmem).2
        rw [dot_add_right, hwv, hbv, zero_add] at h0
        exact absurd h0 (by decide)
    · intro w₁ _ w₂ _ h
      have := congrArg (fun t => t + b) h
      simpa [add_cancel_right_vec] using this
    · intro w hw
      refine ⟨w + b, ?_, add_cancel_right_vec w b⟩
      have hwu := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hwv : dotProduct v w = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h0⟩)
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · rw [dot_add_right, hwu, hbu, zero_add]
      · rw [dot_add_right, hwv, hbv]; decide
  have hpart_u : (Wu \ Wv).card + (Wu ∩ Wv).card = Wu.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Wu Wv), Finset.sdiff_union_inter]
  have hpart_v : (Wv \ Wu).card + (Wu ∩ Wv).card = Wv.card := by
    rw [Finset.inter_comm Wu Wv, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Wv Wu),
      Finset.sdiff_union_inter]
  have hinter_card : (Wu ∩ Wv).card = 2 := by omega
  have hsd_card : (symmDiff Wu Wv).card = 4 := by
    have hSD : symmDiff Wu Wv = (Wu \ Wv) ∪ (Wv \ Wu) := rfl
    have hdisj : Disjoint (Wu \ Wv) (Wv \ Wu) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hSD, Finset.card_union_of_disjoint hdisj]
    omega
  have h0in : (0 : Fin 3 → ZMod 2) ∈ Wu ∩ Wv := by simp [Wu, Wv]
  have ha_ex : ((Wu ∩ Wv).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0in, hinter_card]; omega
  rcases ha_ex with ⟨a, ha⟩
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have haI : a ∈ Wu ∩ Wv := (Finset.mem_erase.mp ha).2
  have hau : dotProduct u a = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp haI).1).2
  have hav : dotProduct v a = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp haI).2).2
  have hsum_eq : b + (b + a) + c = c + a := by rw [add_cancel_left_vec, add_comm]
  have h1 : b ≠ b + a := by
    intro h
    have := congrArg (fun t => b + t) h
    rw [add_self_vec, add_cancel_left_vec] at this
    exact ha0 this.symm
  have h2 : b ≠ c := by
    intro h; subst h; rw [hbu] at hcu_eq; exact absurd hcu_eq (by decide)
  have h3 : b + a ≠ c := by
    intro h
    have := congrArg (dotProduct u) h
    rw [dot_add_right, hbu, hau, zero_add, hcu_eq] at this
    exact absurd this (by decide)
  have h4 : b ≠ c + a := by
    intro h
    have := congrArg (dotProduct u) h
    rw [hbu, dot_add_right, hcu_eq, hau, add_zero] at this
    exact absurd this (by decide)
  have h5 : b + a ≠ c + a := by
    intro h
    have := congrArg (fun t => t + a) h
    rw [add_cancel_right_vec, add_cancel_right_vec] at this
    exact h2 this
  have h6 : c ≠ c + a := by
    intro h
    have := congrArg (fun t => c + t) h
    rw [add_self_vec, add_cancel_left_vec] at this
    exact ha0 this.symm
  refine ⟨b, b + a, c, h1, h2, h3, ?_⟩
  rw [hsum_eq]
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hSD : symmDiff Wu Wv = (Wu \ Wv) ∪ (Wv \ Wu) := rfl
    rw [hSD]
    rcases hw with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ hb
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hbu, hau, zero_add]
      · intro hm
        have h0 := (Finset.mem_filter.mp hm).2
        rw [dot_add_right, hbv, hav, add_zero] at h0
        exact absurd h0 (by decide)
    · exact Finset.mem_union_right _ hc
    · apply Finset.mem_union_right
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [dot_add_right, hcv_eq, hav, zero_add]
      · intro hm
        have h0 := (Finset.mem_filter.mp hm).2
        rw [dot_add_right, hcu_eq, hau, add_zero] at h0
        exact absurd h0 (by decide)
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton, hsd_card]
    · simp [h6]
    · simp [h3, h5]
    · simp [h1, h2, h4]

lemma sum_nonzero_three :
    (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y ≠ 0), y) = 0 := by
  have hall : (∑ y : Fin 3 → ZMod 2, y) = 0 := sum_id_vec (by decide)
  have hsplit : (∑ y : Fin 3 → ZMod 2, y) =
      (0 : Fin 3 → ZMod 2) + ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → ZMod 2 => y ≠ 0), y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → ZMod 2))]
    refine congrArg ((0 : Fin 3 → ZMod 2) + ·) (Finset.sum_congr ?_ (fun _ _ => rfl))
    ext y; simp [Finset.mem_erase]
  rw [hall, zero_add] at hsplit
  exact hsplit.symm

lemma count_hyperplanes_odd_three (x : Fin 3 → ZMod 2) :
    ((Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
      (fun u => dotProduct u x = 0)).card % 2 = 1 := by
  by_cases hx : x = 0
  · subst hx
    have heq : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
        (fun u => dotProduct u 0 = 0) = (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0 := by
      ext u; simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec]
    decide
  · have hhyp := card_hyperplane (by decide : 1 ≤ 3) hx
    have h0in : (0 : Fin 3 → ZMod 2) ∈
        Finset.univ.filter (fun u : Fin 3 → ZMod 2 => dotProduct u x = 0) := by
      simp
    have heq : (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)).filter
        (fun u => dotProduct u x = 0) =
        (Finset.univ.filter (fun u : Fin 3 → ZMod 2 => dotProduct u x = 0)).erase 0 := by
      ext u; simp [Finset.mem_erase, and_comm]
    rw [heq, Finset.card_erase_of_mem h0in, hhyp]
    decide

lemma nsmul_vec_eq_of_mod_two_eq_one {n : ℕ} (k : ℕ) (hk : k % 2 = 1) (v : Fin n → ZMod 2) :
    k • v = v := by
  have hdiv : k = 2 * (k / 2) + 1 := by omega
  rw [hdiv, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, add_self_vec, smul_zero, zero_add]

lemma sum_four_ne_zero_of_isAPN {n : ℕ} {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : IsAPN F)
    {x y z : Fin n → ZMod 2} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∑ w ∈ ({x, y, z, x + y + z} : Finset (Fin n → ZMod 2)), F w) ≠ 0 := by
  have hxw : x ≠ x + y + z := by
    intro h
    have h' := congrArg (fun u => x + u) h
    rw [add_self_vec] at h'
    have h'' : x + (x + y + z) = y + z := by rw [add_assoc, add_cancel_left_vec]
    rw [h''] at h'
    exact hyz ((add_eq_zero_iff_vec y z).mp h'.symm)
  have hyw : y ≠ x + y + z := by
    intro h
    have h' := congrArg (fun u => y + u) h
    rw [add_self_vec] at h'
    have h'' : y + (x + y + z) = x + z := by
      rw [add_comm x y, add_assoc, add_cancel_left_vec]
    rw [h''] at h'
    exact hxz ((add_eq_zero_iff_vec x z).mp h'.symm)
  have hzw : z ≠ x + y + z := by
    intro h
    have h' := congrArg (fun u => u + z) h
    rw [add_self_vec, add_cancel_right_vec] at h'
    exact hxy ((add_eq_zero_iff_vec x y).mp h'.symm)
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have h4 := (isAPN_iff_four_sum_ne_zero F).mp hF x y z hxy hxz hyz
    simpa [add_assoc] using h4
  · simp [hzw]
  · simp [hyz, hyw]
  · simp [hxy, hxz, hxw]

/-- Every APN function on `𝔽₂³` sums to zero over `𝔽₂³`. -/
theorem sum_eq_zero_of_isAPN_three {F : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)} (hF : IsAPN F) :
    (∑ x : Fin 3 → ZMod 2, F x) = 0 := by
  let U : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun u : Fin 3 → ZMod 2 => u ≠ 0)
  let W : (Fin 3 → ZMod 2) → Finset (Fin 3 → ZMod 2) :=
    fun u => Finset.univ.filter (fun x : Fin 3 → ZMod 2 => dotProduct u x = 0)
  let s : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun u => ∑ x ∈ W u, F x
  have hs_ne0 : ∀ u ∈ U, s u ∈ U := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    rcases plane_of_hyperplane_three hu0 with ⟨a, b, ha, hb, hab, hW⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∑ x ∈ W u, F x) ≠ 0
    have hW' : W u = {0, a, b, 0 + a + b} := by simpa [zero_add] using hW
    rw [hW']
    exact sum_four_ne_zero_of_isAPN hF ha.symm hb.symm hab
  have hs_inj : Set.InjOn s (U : Set (Fin 3 → ZMod 2)) := by
    intro u hu v hv huv
    by_contra hne
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    rcases plane_of_symmDiff_three hu0 hv0 hne with ⟨x, y, z, hxy, hxz, hyz, hSD⟩
    have hzero : ∑ w ∈ symmDiff (W u) (W v), F w = 0 := by
      rw [← sum_symmDiff_vec F (W u) (W v)]
      change s u + s v = 0
      rw [huv, add_self_vec]
    rw [hSD] at hzero
    exact sum_four_ne_zero_of_isAPN hF hxy hxz hyz hzero
  have himg : U.image s = U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      exact hs_ne0 u hu
    · rw [Finset.card_image_of_injOn hs_inj]
  have hsum_s_zero : (∑ u ∈ U, s u) = 0 := by
    have himg_sum := Finset.sum_image (f := id) (g := s) (s := U)
      (fun u hu v hv h => hs_inj hu hv h)
    rw [himg] at himg_sum
    simpa using himg_sum.symm.trans sum_nonzero_three
  have hdouble : (∑ u ∈ U, s u) = ∑ x : Fin 3 → ZMod 2, F x := by
    calc ∑ u ∈ U, ∑ x ∈ W u, F x
        = ∑ u ∈ U, ∑ x : Fin 3 → ZMod 2, if dotProduct u x = 0 then F x else 0 := by
            congr 1; funext u; rw [Finset.sum_filter]
      _ = ∑ x : Fin 3 → ZMod 2, ∑ u ∈ U, if dotProduct u x = 0 then F x else 0 := Finset.sum_comm
      _ = ∑ x : Fin 3 → ZMod 2, (U.filter (fun u => dotProduct u x = 0)).card • F x := by
            congr 1; funext x; rw [← Finset.sum_filter, Finset.sum_const]
      _ = ∑ x : Fin 3 → ZMod 2, F x := by
            congr 1; funext x
            exact nsmul_vec_eq_of_mod_two_eq_one _ (count_hyperplanes_odd_three x) (F x)
  rw [← hdouble, hsum_s_zero]

/-- Complete unconditional proof of `apn-degree-n` for `n = 3`. -/
theorem no_deg_n_three {F : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)} (hF : IsAPN F) :
    ¬ HasAlgDegreeN F := by
  rw [hasAlgDegreeN_iff_sum_ne_zero]
  exact not_not.mpr (sum_eq_zero_of_isAPN_three hF)

/-! ### Section 4: Walsh parity obstruction and complete proof for plateaued functions -/

lemma dot_sum_right {n : ℕ} {α : Type*} (s : Finset α) (b : Fin n → ZMod 2)
    (g : α → Fin n → ZMod 2) :
    dotProduct b (∑ x ∈ s, g x) = ∑ x ∈ s, dotProduct b (g x) := by
  unfold dotProduct
  calc ∑ i : Fin n, b i * (∑ x ∈ s, g x) i
      = ∑ i : Fin n, ∑ x ∈ s, b i * g x i := by
          congr 1; funext i; rw [Finset.sum_apply, Finset.mul_sum]
    _ = ∑ x ∈ s, ∑ i : Fin n, b i * g x i := Finset.sum_comm

/-- For `n ≥ 2` and any component `b` with `b ⬝ᵥ (∑ x, F x) = 1`, every Walsh coefficient
`W_F(a, b)` satisfies `W_F(a, b) ≡ 2 (mod 4)`. -/
theorem walsh_mod_four_of_dot_sum_eq_one {n : ℕ} (hn : 2 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) {b : Fin n → ZMod 2}
    (hb : dotProduct b (∑ x : Fin n → ZMod 2, F x) = 1) (a : Fin n → ZMod 2) :
    (4 : ℤ) ∣
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) - 2 := by
  let S1 := Finset.univ.filter (fun x : Fin n → ZMod 2 => dotProduct a x + dotProduct b (F x) = 1)
  have hwalsh :
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) =
        (2 ^ n : ℤ) - 2 * (S1.card : ℤ) := by
    have hterm : ∀ x : Fin n → ZMod 2,
        (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val =
          1 - if dotProduct a x + dotProduct b (F x) = 1 then (2 : ℤ) else 0 := by
      intro x
      rcases zmod2_eq_zero_or_one (dotProduct a x + dotProduct b (F x)) with h | h <;> rw [h]
      · simp
      · simp [chi_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    push_cast; rfl
  have hodd_zmod : (S1.card : ZMod 2) = 1 := by
    have h1 : (S1.card : ZMod 2) = ∑ _x ∈ S1, (1 : ZMod 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ _x ∈ S1, (1 : ZMod 2)) =
        ∑ x : Fin n → ZMod 2, (dotProduct a x + dotProduct b (F x)) := by
      rw [Finset.sum_filter]
      congr 1; funext x
      rcases zmod2_eq_zero_or_one (dotProduct a x + dotProduct b (F x)) with h | h <;> simp [h]
    rw [h1, h2, Finset.sum_add_distrib, ← dot_sum_right, ← dot_sum_right, sum_id_vec hn,
      dot_zero_right, zero_add, hb]
  have hodd : S1.card % 2 = 1 := by
    have hdiv : S1.card = 2 * (S1.card / 2) + S1.card % 2 := (Nat.div_add_mod S1.card 2).symm
    have hcast : ((S1.card : ℕ) : ZMod 2) = ((S1.card % 2 : ℕ) : ZMod 2) := by
      conv_lhs => rw [hdiv]
      push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, zero_add]
    rw [hcast] at hodd_zmod
    have hlt : S1.card % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases S1.card % 2
    · simp at hodd_zmod
    · rfl
  have h4pow : (4 : ℤ) ∣ (2 ^ n : ℤ) := by
    have hle : 2 ≤ n := hn
    have h2 : (4 : ℤ) = (2 ^ 2 : ℤ) := by norm_num
    rw [h2]
    exact pow_dvd_pow (2 : ℤ) hle
  rw [hwalsh]
  have hdiv2 : (S1.card : ℤ) = 2 * ((S1.card / 2 : ℕ) : ℤ) + 1 := by omega
  rw [hdiv2]
  have hrewrite :
      (2 ^ n : ℤ) - 2 * (2 * ((S1.card / 2 : ℕ) : ℤ) + 1) - 2 =
        (2 ^ n : ℤ) - 4 * (((S1.card / 2 : ℕ) : ℤ) + 1) := by ring
  rw [hrewrite]
  exact dvd_sub h4pow (dvd_mul_right 4 _)

lemma sum_walsh_sq {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    (∑ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 2) =
      (2 ^ (2 * n) : ℤ) := by
  have hsq : ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 2 =
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (-1 : ℤ) ^ (dotProduct a (x + y)).val * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    congr 1; funext x
    congr 1; funext y
    rw [chi_add, chi_add, dot_add_right, dot_add_right, chi_add, chi_add]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin n → ZMod 2,
      (∑ a : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (-1 : ℤ) ^ (dotProduct a (x + y)).val * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val) =
        (2 ^ n : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    calc ∑ y : Fin n → ZMod 2, ∑ a : Fin n → ZMod 2,
            (-1 : ℤ) ^ (dotProduct a (x + y)).val * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val
        = ∑ y : Fin n → ZMod 2,
            (∑ a : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a (x + y)).val) *
              (-1 : ℤ) ^ (dotProduct b (F x + F y)).val := by
            congr 1; funext y; rw [Finset.sum_mul]
      _ = ∑ y : Fin n → ZMod 2,
            (if x + y = 0 then (2 ^ n : ℤ) else 0) * (-1 : ℤ) ^ (dotProduct b (F x + F y)).val := by
            congr 1; funext y; rw [sum_chi_dot]
      _ = (2 ^ n : ℤ) := by
            rw [Finset.sum_eq_single x]
            · simp [add_self_vec]
            · intro y _ hyx
              have hne : x + y ≠ 0 := fun h => hyx ((add_eq_zero_iff_vec x y).mp h).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_add, two_mul]

lemma not_sq_eq_pow_two_odd : ∀ m k : ℕ, k ^ 2 ≠ 2 ^ (2 * m + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    norm_num at hk
    have hk2 : k ≤ 1 := by nlinarith
    interval_cases k <;> omega
  | succ m ih =>
    intro k hk
    have h2dvd : 2 ∣ k ^ 2 := by
      rw [hk, pow_succ]
      exact dvd_mul_left 2 _
    have hk2 : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    rcases hk2 with ⟨j, rfl⟩
    have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
      rw [this, pow_add]; ring
    rw [hpow] at hk
    have hj : j ^ 2 = 2 ^ (2 * m + 1) := by nlinarith
    exact ih j hj

/-- Complete unconditional proof for all plateaued functions (`n ≥ 3`): no plateaued function
on `𝔽₂ⁿ` has algebraic degree `n` (even without assuming APN). -/
theorem not_hasAlgDegreeN_of_isPlateaued {n : ℕ} (hn : 3 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hP : ∀ b : Fin n → ZMod 2, b ≠ 0 → ∃ lam : ℕ, ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) = 0 ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) = (lam : ℤ) ∨
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) = -(lam : ℤ)) :
    ¬ HasAlgDegreeN F := by
  rw [hasAlgDegreeN_iff_sum_ne_zero]
  intro hsum
  rcases exists_dot_eq_one hsum with ⟨b, hb⟩
  have hb0 : b ≠ 0 := by
    intro h; subst h; rw [dot_zero_left] at hb; exact absurd hb (by decide)
  rcases hP b hb0 with ⟨lam, hlam⟩
  have hmod : ∀ a : Fin n → ZMod 2,
      (4 : ℤ) ∣ (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) - 2 :=
    fun a => walsh_mod_four_of_dot_sum_eq_one (by omega) F hb a
  have hsq_all : ∀ a : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) ^ 2 = (lam : ℤ) ^ 2 := by
    intro a
    rcases hlam a with h0 | hp | hm
    · have h4 := hmod a
      rw [h0] at h4
      norm_num at h4
    · rw [hp]
    · rw [hm]; ring
  have hparseval := sum_walsh_sq F b
  simp_rw [hsq_all] at hparseval
  rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul] at hparseval
  have hpow2 : (2 ^ (2 * n) : ℤ) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by rw [two_mul, pow_add]
  rw [hpow2] at hparseval
  push_cast at hparseval
  have hpos : (2 ^ n : ℤ) ≠ 0 := by positivity
  have hlam_sq : (lam : ℤ) ^ 2 = (2 ^ n : ℤ) := mul_left_cancel₀ hpos hparseval
  have hlam_nat : lam ^ 2 = 2 ^ n := by exact_mod_cast hlam_sq
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm2 : 2 ≤ m := by omega
    have hpow_m : lam ^ 2 = (2 ^ m) ^ 2 := by rw [hlam_nat, hm, pow_add, sq]
    have hlam_eq : lam = 2 ^ m := Nat.pow_left_injective (by decide : 2 ≠ 0) hpow_m
    have h4lam : (4 : ℤ) ∣ (lam : ℤ) := by
      rw [hlam_eq]
      have h4 : (4 : ℤ) = (2 ^ 2 : ℤ) := by norm_num
      rw [h4]
      exact_mod_cast pow_dvd_pow 2 hm2
    have h0 := hmod 0
    rcases hlam 0 with h | h | h
    · rw [h] at h0; norm_num at h0
    · rw [h] at h0
      have h4two : (4 : ℤ) ∣ (2 : ℤ) := by
        have := dvd_sub h4lam h0
        simp at this
      norm_num at h4two
    · rw [h] at h0
      have h4two : (4 : ℤ) ∣ (2 : ℤ) := by
        have := dvd_sub (dvd_neg.mpr h4lam) h0
        simp at this
      norm_num at h4two
  · rw [hm] at hlam_nat
    exact not_sq_eq_pow_two_odd m lam hlam_nat

/-! ### Section 5: Equivalent reduction hypotheses and main theorem -/

/-- Remaining open case 1 (even dimensions `n ≥ 4`): every normalized APN function `F` with
`F 0 = 0` whose odd-parity components (`b ⬝ᵥ ∑ F = 1`) satisfy `4 ∣ W_F(a, b) - 2` for all `a`
must satisfy `∑ x, F x = 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ F : (Fin n → ZMod 2) → (Fin n → ZMod 2),
    IsAPN F → F 0 = 0 →
    (∀ b : Fin n → ZMod 2, dotProduct b (∑ x : Fin n → ZMod 2, F x) = 1 →
      ∀ a : Fin n → ZMod 2,
        (4 : ℤ) ∣ (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) - 2) →
    (∑ x : Fin n → ZMod 2, F x) = 0

/-- Remaining open case 2 (odd dimensions `n ≥ 5`): every normalized APN function `F` with
`F 0 = 0` whose odd-parity components (`b ⬝ᵥ ∑ F = 1`) satisfy `4 ∣ W_F(a, b) - 2` for all `a`
must satisfy `∑ x, F x = 0`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ F : (Fin n → ZMod 2) → (Fin n → ZMod 2),
    IsAPN F → F 0 = 0 →
    (∀ b : Fin n → ZMod 2, dotProduct b (∑ x : Fin n → ZMod 2, F x) = 1 →
      ∀ a : Fin n → ZMod 2,
        (4 : ℤ) ∣ (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (F x)).val) - 2) →
    (∑ x : Fin n → ZMod 2, F x) = 0

theorem main : H1 → H2 → type_of% @OMA.S_apn_degree_n.main := by
  intro h₁ h₂ n hn F hF
  by_cases hn3 : n = 3
  · subst hn3
    exact no_deg_n_three hF
  have hn4 : 4 ≤ n := by omega
  rw [hasAlgDegreeN_iff_sum_ne_zero]
  rw [not_not]
  let H : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => F x + F 0
  have hH0 : H 0 = 0 := by simp [H, add_self_vec]
  have hH_apn : IsAPN H := isAPN_add_const hF (F 0)
  have hsum_eq : (∑ x : Fin n → ZMod 2, H x) = ∑ x : Fin n → ZMod 2, F x := by
    dsimp only [H]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    rw [hpow, mul_nsmul, two_nsmul, add_self_vec, smul_zero, add_zero]
  rw [← hsum_eq]
  have hmod : ∀ b : Fin n → ZMod 2, dotProduct b (∑ x : Fin n → ZMod 2, H x) = 1 →
      ∀ a : Fin n → ZMod 2,
        (4 : ℤ) ∣ (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct a x + dotProduct b (H x)).val) - 2 :=
    fun b hb a => walsh_mod_four_of_dot_sum_eq_one (by omega) H hb a
  rcases Nat.even_or_odd n with hev | hodd
  · exact h₁ n hn4 hev H hH_apn hH0 hmod
  · have hn5 : 5 ≤ n := by
      rcases hodd with ⟨m, hm⟩
      omega
    exact h₂ n hn5 hodd H hH_apn hH0 hmod

/-- No strength is lost: the original conjecture implies both `H1` and `H2`. -/
theorem necessary (h : type_of% @OMA.S_apn_degree_n.main) : H1 ∧ H2 := by
  constructor
  · intro n hn _ F hF _ _
    have hnd := h n (by omega) F hF
    rw [hasAlgDegreeN_iff_sum_ne_zero] at hnd
    exact not_not.mp hnd
  · intro n hn _ F hF _ _
    have hnd := h n (by omega) F hF
    rw [hasAlgDegreeN_iff_sum_ne_zero] at hnd
    exact not_not.mp hnd

end OMA.R_apn_degree_n_R1
