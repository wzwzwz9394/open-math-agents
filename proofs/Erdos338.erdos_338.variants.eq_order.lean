import FormalConjectures.ErdosProblems.«338»

/-!
# A generating-polynomial criterion for equality of the two orders

Use only the ordinary truncated generating polynomial P of A and its dilates
P(X^i). Form the Newton transforms E_j by the signed recurrence below.
For example E₂ = (P² − P(X²))/2 and
E₃ = (P³ − 3 P P(X²) + 2 P(X³))/6.

For each h, if the coefficient of X^m in 1 + P + ... + P^h is eventually
positive, require the same of E₀ + ... + E_h. Here P is truncated through
degree m. This criterion uses polynomial operations and coefficient
comparisons alone. In particular it can be tested at a given h and m
without listing representations or subsets. The identities are proved by
specializing the Newton identities at the monomials of P.
-/

open Finset Polynomial Filter

namespace OMA.Newton338

noncomputable def transform (P : ℚ[X]) : ℕ → ℚ[X]
  | 0 => 1
  | k+1 => C (((k+1 : ℕ) : ℚ)⁻¹) * ((-1) ^ (k + 1 + 1) *
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal (k+1)).filter (fun a => a.1 < k+1),
        (-1) ^ a.1 * (if _ : a.1 < k+1 then transform P a.1 else 0) * P.comp (X ^ a.2))
termination_by k => k
decreasing_by assumption

noncomputable def prefixPoly (A : Set ℕ) (m : ℕ) : ℚ[X] := by
  classical
  exact ∑ a ∈ (range (m+1)).filter (· ∈ A), X ^ a

def test (A : Set ℕ) : Prop :=
  ∀ h : ℕ, (∀ᶠ m : ℕ in atTop, 0 < (∑ j ∈ range (h+1), prefixPoly A m ^ j).coeff m) →
    ∀ᶠ m : ℕ in atTop, 0 < (∑ j ∈ range (h+1), transform (prefixPoly A m) j).coeff m

noncomputable def poly (s : Finset ℕ) : ℚ[X] := ∑ a ∈ s, X ^ a

lemma psum_eq (s : Finset ℕ) (j : ℕ) :
    MvPolynomial.aeval (fun a : s => (X : ℚ[X]) ^ a.val) (MvPolynomial.psum s ℚ j) =
      (poly s).comp (X ^ j) := by
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X, poly, Polynomial.sum_comp,
    pow_comp, X_comp, univ_eq_attach]
  rw [← sum_attach s (fun a => ((X : ℚ[X]) ^ j) ^ a)]
  exact sum_congr rfl fun a _ => by simp only [← pow_mul, mul_comm a.val j]

set_option maxHeartbeats 1000000 in
lemma transform_eq (s : Finset ℕ) (j : ℕ) :
    transform (poly s) j =
      MvPolynomial.aeval (fun a : s => (X : ℚ[X]) ^ a.val) (MvPolynomial.esymm s ℚ j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [transform]
    | succ k =>
      let φ := MvPolynomial.aeval (R := ℚ) (fun a : s => (X : ℚ[X]) ^ a.val)
      have hh := congrArg φ (MvPolynomial.mul_esymm_eq_sum s ℚ (k+1))
      simp only [map_mul, map_natCast, map_sum, map_neg, map_one, map_pow] at hh
      rw [transform]
      apply mul_left_cancel₀ (show ((k+1 : ℕ) : ℚ[X]) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
      have hcancel : ((k+1 : ℕ) : ℚ[X]) * C (((k+1 : ℕ) : ℚ)⁻¹) = 1 := by
        rw [← map_natCast C, ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
      rw [← mul_assoc, hcancel, one_mul]
      dsimp [φ] at hh
      rw [hh]
      apply congrArg (fun p : ℚ[X] => (-1) ^ (k+1+1) * p)
      refine sum_congr rfl fun a ha => ?_
      have hlt : a.1 < k+1 := (mem_filter.mp ha).2
      rw [dif_pos hlt, ih a.1 hlt, psum_eq]

lemma transform_sum (s : Finset ℕ) (j : ℕ) :
    transform (poly s) j = ∑ T ∈ s.powersetCard j, (X : ℚ[X]) ^ ∑ a ∈ T, a := by
  rw [transform_eq, MvPolynomial.aeval_esymm_eq_multiset_esymm, univ_eq_attach, attach_val]
  have hmap : (s.val.attach.map fun a => (X : ℚ[X]) ^ a.val) =
      s.val.map fun a => (X : ℚ[X]) ^ a := by
    simpa only [Multiset.map_map, Function.comp_def] using
      congrArg (Multiset.map (fun a : ℕ => (X : ℚ[X]) ^ a)) (Multiset.attach_map_val s.val)
  change (s.val.attach.map fun a => (X : ℚ[X]) ^ a.val).esymm j = _
  rw [hmap, esymm_map_val]
  exact sum_congr rfl fun t _ => prod_pow_eq_pow_sum t id X

lemma mpow (T : Multiset ℕ) :
    (T.map fun a => (X : ℚ[X]) ^ a).prod = X ^ T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih => simp [pow_add, ih]

lemma coeff_ordinary (s : Finset ℕ) (j m : ℕ) :
    0 < (poly s ^ j).coeff m ↔
    ∃ T : Multiset ℕ, (∀ x ∈ T, x ∈ s) ∧ T.card = j ∧ T.sum = m := by
  rw [poly, Finset.sum_pow, finsetSum_coeff]
  simp only [mpow, coeff_natCast_mul, coeff_X_pow]
  rw [sum_pos_iff_of_nonneg (fun i _ => by split <;> positivity)]
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, mem_sym_iff.mp ht, Sym.card_coe, by split at hp <;> simp_all⟩
  · rintro ⟨t, ht, hc, he⟩
    refine ⟨Sym.mk t hc, mem_sym_iff.mpr ht, ?_⟩
    simp only [he, if_true, mul_one, Nat.cast_pos]
    exact Nat.multinomial_pos _ _

lemma coeff_newton (s : Finset ℕ) (j m : ℕ) :
    0 < (transform (poly s) j).coeff m ↔
      ∃ T : Finset ℕ, T ⊆ s ∧ T.card = j ∧ ∑ x ∈ T, x = m := by
  rw [transform_sum, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [sum_pos_iff_of_nonneg (fun _ _ => by split <;> norm_num)]
  simp [mem_powersetCard, eq_comm, and_assoc, apply_ite (fun x : ℚ => 0 < x)]

lemma ordinary_nn (s : Finset ℕ) (j m : ℕ) : 0 ≤ (poly s ^ j).coeff m := by
  rw [poly, Finset.sum_pow, finsetSum_coeff]
  simp only [mpow, coeff_natCast_mul, coeff_X_pow]
  exact sum_nonneg fun i _ => by split <;> positivity

lemma newton_nn (s : Finset ℕ) (j m : ℕ) : 0 ≤ (transform (poly s) j).coeff m := by
  rw [transform_sum, finsetSum_coeff]
  simp only [coeff_X_pow]
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma ordinary_criterion (A : Set ℕ) (h : ℕ) :
    (∀ᶠ m : ℕ in atTop, 0 < (∑ j ∈ range (h+1), prefixPoly A m ^ j).coeff m) ↔
    Erdos338.HasOrder A h := by
  classical
  unfold Erdos338.HasOrder
  apply eventually_congr
  filter_upwards with m
  let s := (range (m+1)).filter (· ∈ A)
  change 0 < (∑ j ∈ range (h+1), poly s ^ j).coeff m ↔ _
  rw [finsetSum_coeff, sum_pos_iff_of_nonneg (fun i _ => ordinary_nn s i m)]
  simp only [coeff_ordinary, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨j, hj, T, ht, hc, he⟩
    exact ⟨T, fun x hx => (mem_filter.mp (ht _ hx)).2, hc.trans_le hj, he⟩
  · rintro ⟨T, ht, hc, he⟩
    refine ⟨T.card, hc, T, fun x hx => mem_filter.mpr ⟨mem_range.mpr ?_, ht _ hx⟩, rfl, he⟩
    have := Multiset.single_le_sum (s := T) (fun _ _ => Nat.zero_le _) x hx
    omega

lemma newton_criterion (A : Set ℕ) (h : ℕ) :
    (∀ᶠ m : ℕ in atTop, 0 < (∑ j ∈ range (h+1), transform (prefixPoly A m) j).coeff m) ↔
    Erdos338.HasRestrictedOrder A h := by
  classical
  unfold Erdos338.HasRestrictedOrder
  apply eventually_congr
  filter_upwards with m
  let s := (range (m+1)).filter (· ∈ A)
  change 0 < (∑ j ∈ range (h+1), transform (poly s) j).coeff m ↔ _
  rw [finsetSum_coeff, sum_pos_iff_of_nonneg (fun i _ => newton_nn s i m)]
  simp only [coeff_newton, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨j, hj, T, ht, hc, he⟩
    exact ⟨T, fun x hx => (mem_filter.mp (ht hx)).2, hc.trans_le hj, he⟩
  · rintro ⟨T, ht, hc, he⟩
    refine ⟨T.card, hc, T, fun x hx => mem_filter.mpr ⟨mem_range.mpr ?_, ht _ hx⟩, rfl, he⟩
    have := single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx
    omega

lemma restricted_of_le {A : Set ℕ} {h : ℕ} (hle : Erdos338.restrictedOrder A ≤ h) :
    Erdos338.HasRestrictedOrder A h := by
  by_contra hbad
  have hg : ((h+1 : ℕ) : ℕ∞) ≤ Erdos338.restrictedOrder A := by
    refine le_iInf fun k => le_iInf fun hk => Nat.cast_le.mpr (Nat.lt_of_not_ge fun hk' => hbad ?_)
    filter_upwards [hk] with m hm
    obtain ⟨T, ht, hc, he⟩ := hm
    exact ⟨T, ht, hc.trans hk', he⟩
  have := Nat.cast_le (α := ℕ∞) |>.mp (hg.trans hle)
  omega

lemma characterization (A : Set ℕ) :
    Erdos338.restrictedOrder A = Erdos338.basisOrder A ↔ test A := by
  simp only [test, ordinary_criterion, newton_criterion]
  constructor
  · intro he h hh
    apply restricted_of_le
    rw [he]
    exact iInf_le_of_le h (iInf_le_of_le hh le_rfl)
  · intro ht
    apply le_antisymm
    · exact le_iInf fun h => le_iInf fun hh =>
        iInf_le_of_le h (iInf_le_of_le (ht h hh) le_rfl)
    · refine le_iInf fun h => le_iInf fun hh => iInf_le_of_le h
        (iInf_le_of_le (show Erdos338.HasOrder A h from ?_) le_rfl)
      filter_upwards [hh] with m hm
      obtain ⟨T, hT, hc, he⟩ := hm
      exact ⟨T.val, hT, hc, (sum_val T).trans he⟩

end OMA.Newton338

def OMA.answer : Set ℕ → Prop := OMA.Newton338.test

theorem OMA.solution : Erdos338.erdos_338.variants.eq_order.answer = OMA.answer →
    type_of% @Erdos338.erdos_338.variants.eq_order := by
  intro ha
  rw [ha]
  exact fun A _ => OMA.Newton338.characterization A
