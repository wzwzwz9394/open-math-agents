import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1

/- Exact Euler product bounds for a squarefree root of an odd almost-perfect square. -/
namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def ratio (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) + 1 / (p : ℚ) ^ 2

private theorem ratio_ge (p : ℕ) : 1 ≤ ratio p := by
  unfold ratio
  linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity,
    show (0 : ℚ) ≤ 1 / (p : ℚ) ^ 2 by positivity]

private theorem ratio_anti {p q : ℕ} (hp : 0 < p) (hle : p ≤ q) : ratio q ≤ ratio p := by
  have h : (0 : ℚ) < p := by exact_mod_cast hp
  have hab : (p : ℚ) ≤ q := by exact_mod_cast hle
  have hs : (p : ℚ) ^ 2 ≤ (q : ℚ) ^ 2 := pow_le_pow_left₀ h.le hab 2
  unfold ratio
  linarith [one_div_le_one_div_of_le h hab, one_div_le_one_div_of_le (sq_pos_of_pos h) hs]

private def Admissible (p : ℕ) : Prop := p.Prime ∧ (p % 24 = 5 ∨ p % 24 = 23)

private def term (p : ℕ) : ℚ :=
  if 2 ≤ p ∧ p.minFac = p ∧ (p % 24 = 5 ∨ p % 24 = 23) then ratio p else 1

private theorem term_ge (p : ℕ) : 1 ≤ term p := by
  unfold term
  split <;> first | exact ratio_ge p | exact le_rfl

private theorem term_eq {p : ℕ} (h : Admissible p) : term p = ratio p := by
  simp [term, h.1.two_le, h.1.minFac_eq, h.2]

private def block (i : ℕ) : ℚ := ((List.range' (1000 * i + 1) 1000).map term).prod

private def blockBound (i : ℕ) : ℚ :=
  (([156947141, 102329141, 101462778, 100738493, 100671435, 100619401, 100434500,
    100360570, 100317521, 100262824, 100287850, 100243154, 100207813, 100185172,
    100157843, 100161551] : List ℕ)[i]?.getD 0 : ℚ) / 100000000

private theorem block_eq (i : ℕ) :
    (∏ p ∈ Ico (1000 * i + 1) (1000 * (i + 1) + 1), term p) = block i := by
  unfold block
  rw [show 1000 * (i + 1) + 1 = (1000 * i + 1) + 1000 by omega,
    ← List.toFinset_range'_1, List.prod_toFinset _ List.nodup_range']

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
private theorem block_checked (i : ℕ) (hi : i < 16) : block i ≤ blockBound i := by
  interval_cases i <;> decide +kernel

private theorem blockBound_nonneg (i : ℕ) : 0 ≤ blockBound i := by
  unfold blockBound
  positivity

private theorem partial_product (n : ℕ) (hn : n ≤ 16) :
    (∏ p ∈ Ico 1 (1000 * n + 1), term p) ≤ ∏ i ∈ range n, blockBound i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← prod_Ico_consecutive term (show 1 ≤ 1000 * n + 1 by omega)
      (show 1000 * n + 1 ≤ 1000 * (n + 1) + 1 by omega), prod_range_succ]
    refine mul_le_mul (ih (by omega)) ?_ ?_ ?_
    · rw [block_eq]
      exact block_checked n (by omega)
    · exact prod_nonneg (fun p _ => (zero_le_one.trans (term_ge p)))
    · exact prod_nonneg (fun i _ => blockBound_nonneg i)

private theorem pow_times_complement (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n * (1 - (n : ℚ) * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (1 + x) ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℚ) * x) =
          (1 + x) ^ n * ((1 + x) * (1 - ((n : ℚ) + 1) * x)) := by
        rw [Nat.cast_succ, pow_succ, mul_assoc]
      _ ≤ (1 + x) ^ n * (1 - (n : ℚ) * x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [mul_nonneg (show 0 ≤ (n : ℚ) + 1 by positivity) (sq_nonneg x)]
      _ ≤ 1 := ih

private theorem tail_bound (n : ℕ) (hn : n ≤ 4801) :
    ratio 16001 ^ n ≤ 1 / (1 - (n : ℚ) / 16000) := by
  have hpos : (0 : ℚ) < 1 - (n : ℚ) / 16000 := by
    have hn' : (n : ℚ) ≤ 4801 := by exact_mod_cast hn
    linarith
  have hp : ratio 16001 ≤ 1 + (1 : ℚ) / 16000 := by norm_num [ratio]
  apply (le_trans (pow_le_pow_left₀ ((zero_le_one.trans (ratio_ge _))) hp _))
  apply (le_div_iff₀ hpos).2
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using
    pow_times_complement (1 / 16000) (by norm_num) n

private theorem product_cap (S : Finset ℕ) (n : ℕ) (hn : n ≤ 4801) (hc : S.card ≤ n)
    (ha : ∀ p ∈ S, Admissible p) :
    (∏ p ∈ S, ratio p) ≤ (∏ i ∈ range 16, blockBound i) * (1 / (1 - (n : ℚ) / 16000)) := by
  let F := S.filter (fun p => p ≤ 16000)
  have hfs : F ⊆ S := filter_subset _ _
  have hcover : F ⊆ Ico 1 16001 := by
    intro p hp
    obtain ⟨hm, hle⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨(ha p hm).1.one_le, by omega⟩
  have hl : (∏ p ∈ F, ratio p) ≤ ∏ i ∈ range 16, blockBound i := by
    rw [show (∏ p ∈ F, ratio p) = ∏ p ∈ F, term p from
      prod_congr rfl (fun p hp => (term_eq (ha p (hfs hp))).symm)]
    calc
      _ ≤ ∏ p ∈ Ico 1 16001, term p :=
        prod_le_prod_of_subset_of_one_le (f := term) hcover
          (fun p _ => zero_le_one.trans (term_ge p)) (fun p _ _ => term_ge p)
      _ ≤ _ := partial_product 16 (by decide)
  have hh : (∏ p ∈ S \ F, ratio p) ≤ 1 / (1 - (n : ℚ) / 16000) := by
    calc
      _ ≤ ∏ _p ∈ S \ F, ratio 16001 := by
        apply prod_le_prod (fun p _ => zero_le_one.trans (ratio_ge p))
        intro p hp
        obtain ⟨hm, hno⟩ := mem_sdiff.mp hp
        have hh : ¬ p ≤ 16000 := fun hp => hno (mem_filter.mpr ⟨hm, hp⟩)
        exact ratio_anti (by decide : 0 < 16001) (by omega)
      _ = ratio 16001 ^ (S \ F).card := by simp
      _ ≤ ratio 16001 ^ n := pow_le_pow_right₀ (ratio_ge _)
        ((card_le_card sdiff_subset).trans hc)
      _ ≤ _ := tail_bound n hn
  rw [← prod_sdiff hfs (f := ratio), mul_comm (∏ p ∈ S \ F, ratio p)]
  exact mul_le_mul hl hh (prod_nonneg (fun p _ => zero_le_one.trans (ratio_ge p)))
    (prod_nonneg (fun i _ => blockBound_nonneg i))

private theorem cap_2250 :
    (∏ i ∈ range 16, blockBound i) * (1 / (1 - (2250 : ℚ) / 16000)) < (199 : ℚ) / 100 := by
  decide +kernel

private theorem cap_4801 :
    (∏ i ∈ range 16, blockBound i) * (1 / (1 - (4801 : ℚ) / 16000)) <
      ratio 5 * ((199 : ℚ) / 100) := by
  decide +kernel

private theorem sigma_ratio (b : ℕ) (hb : Squarefree b) :
    ((σ 1 (b ^ 2) : ℕ) : ℚ) = (b : ℚ) ^ 2 * ∏ p ∈ b.primeFactors, ratio p := by
  have hprod := congrArg (fun t : ℕ => (t : ℚ)) (Nat.prod_primeFactors_of_squarefree hb)
  rw [Nat.cast_prod] at hprod
  rw [OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1.sigma_square b hb, Nat.cast_prod]
  calc
    _ = ∏ p ∈ b.primeFactors, (p : ℚ) ^ 2 * ratio p := by
      apply prod_congr rfl
      intro p hp
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      unfold ratio
      push_cast
      field_simp
    _ = _ := by rw [prod_mul_distrib, prod_pow, hprod]

private theorem sigma_ratio_lower {b : ℕ} (hb : Squarefree b) (hb10 : 10 ≤ b)
    (h : σ 1 (b ^ 2) + 1 = 2 * b ^ 2) :
    (199 : ℚ) / 100 ≤ ∏ p ∈ b.primeFactors, ratio p := by
  have he : ((σ 1 (b ^ 2) : ℕ) : ℚ) + 1 = 2 * (b : ℚ) ^ 2 := by exact_mod_cast h
  have hb10' : (10 : ℚ) ≤ b := by exact_mod_cast hb10
  have hsq : (100 : ℚ) ≤ (b : ℚ) ^ 2 := by nlinarith only [hb10', sq_nonneg ((b : ℚ) - 10)]
  rw [sigma_ratio b hb] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℚ) < (b : ℚ) ^ 2)
  linarith only [he, hsq]

/-- If 5 divides the root, at least 2251 distinct primes are required. -/
def H1 : Prop := ∀ b : ℕ, Odd b → Squarefree b → 23 ^ 222 ≤ b → 2251 ≤ b.primeFactors.card →
  5 ∣ b → (∀ p ∈ b.primeFactors, p % 24 = 5 ∨ p % 24 = 23) → σ 1 (b ^ 2) + 1 = 2 * b ^ 2 →
  ∀ q : ℕ, q.Prime → 2 ^ ((b ^ 2).log2 + 1) < q → 2 * b ^ 2 ≤ q

/-- Without the factor 5, at least 4801 distinct primes are required. -/
def H2 : Prop := ∀ b : ℕ, Odd b → Squarefree b → 23 ^ 222 ≤ b → 4801 ≤ b.primeFactors.card →
  ¬ 5 ∣ b → (∀ p ∈ b.primeFactors, p % 24 = 5 ∨ p % 24 = 23) → σ 1 (b ^ 2) + 1 = 2 * b ^ 2 →
  ∀ q : ℕ, q.Prime → 2 ^ ((b ^ 2).log2 + 1) < q → 2 * b ^ 2 ≤ q

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1.H1 := by
  intro hfive hnofive b ho hb hlarge _ hclasses he
  have hb10 : 10 ≤ b := (show 10 ≤ 23 by decide).trans
    ((Nat.le_self_pow (by decide : 222 ≠ 0) 23).trans hlarge)
  have hlo := sigma_ratio_lower hb hb10 he
  have ha (p : ℕ) (hp : p ∈ b.primeFactors) : Admissible p :=
    ⟨Nat.prime_of_mem_primeFactors hp, hclasses p hp⟩
  by_cases h5 : 5 ∣ b
  · apply hfive b ho hb hlarge _ h5 hclasses he
    by_contra! h
    exact (not_lt_of_ge hlo) ((product_cap _ 2250 (by decide) (by omega) ha).trans_lt cap_2250)
  · apply hnofive b ho hb hlarge _ h5 hclasses he
    by_contra! h
    have hnot : 5 ∉ b.primeFactors := fun hp => h5 (Nat.dvd_of_mem_primeFactors hp)
    have hcard : (insert 5 b.primeFactors).card ≤ 4801 := by rw [card_insert_of_notMem hnot]; omega
    have hain (p : ℕ) (hp : p ∈ insert 5 b.primeFactors) : Admissible p := by
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨by decide, Or.inl rfl⟩
      · exact ha p hp
    have hcap := (product_cap _ 4801 (by decide) hcard hain).trans_lt cap_4801
    rw [prod_insert hnot] at hcap
    exact (not_lt_of_ge hlo) (lt_of_mul_lt_mul_left hcap (zero_le_one.trans (ratio_ge _)))

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1
