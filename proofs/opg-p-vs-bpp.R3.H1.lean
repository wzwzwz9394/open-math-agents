import OMAReductions.R_opg_p_vs_bpp_R3

/-!
# Proof of `opg-p-vs-bpp.R3.H1`: Chernoff Exponential Error Amplification

Proves the discrete exponential-moment (Chernoff) bound for `(2 * k + 1)`-fold majority voting
on a `2/3`-accurate Boolean verifier using the integer weight `w(y) = if f y ≠ b then 2 else 1`:

  `3 * 9^k * |Bad| ≤ 2 * 8^k * M^(2*k + 1)`

Specializing to `k = 6 * n + 9` and `M = 2^m`, induction on `n` using `2 * 8^6 < 9^6` and
`2^2 * 2 * 8^9 < 3 * 9^9` yields `2^(n + 2) * |Bad| < (2^m)^(2*k + 1)`.
-/

private lemma card_filter_fin_eq_range (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun r : Fin M => P r.val).card =
      ((Finset.range M).filter P).card := by
  refine Finset.card_bij (fun (r : Fin M) _ => r.val) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_range.mpr r.isLt, hr.2⟩
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    exact ⟨⟨a, ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩

private lemma majority_disagree_iff {k M : ℕ} (f : ℕ → Bool) (b : Bool)
    (r : Fin (2 * k + 1) → Fin M) :
    (decide (k < (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val = true).card) ≠ b) ↔
      k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val ≠ b).card := by
  have hpart :
      (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val = true).card +
        (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ f (r i).val = true).card = 2 * k + 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 1))))
        (fun i => f (r i).val = true)
  cases b with
  | true =>
    have hfilt :
        (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val ≠ true) =
          (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ f (r i).val = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [hfilt]
    simp only [ne_eq, decide_eq_true_eq]
    omega
  | false =>
    have hfilt :
        (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val ≠ false) =
          (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases f (r i).val <;> simp
    rw [hfilt]
    simp only [ne_eq, decide_eq_false_iff_not, not_not]
    omega

private lemma prod_weight_eq_two_pow {k M : ℕ} (f : ℕ → Bool) (b : Bool)
    (r : Fin (2 * k + 1) → Fin M) :
    (∏ i : Fin (2 * k + 1), if f (r i).val ≠ b then (2 : ℕ) else 1) =
      2 ^ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val ≠ b).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sum_weight_single {M : ℕ} (f : ℕ → Bool) (b : Bool)
    (hgood : 2 * M ≤ 3 * (Finset.univ.filter fun r : Fin M => f r.val = b).card) :
    3 * (∑ y : Fin M, if f y.val ≠ b then (2 : ℕ) else 1) ≤ 4 * M := by
  have hpart :
      (Finset.univ.filter fun y : Fin M => f y.val = b).card +
        (Finset.univ.filter fun y : Fin M => ¬ f y.val = b).card = M := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (fun y => f y.val = b)
  have hsum :
      (∑ y : Fin M, if f y.val ≠ b then (2 : ℕ) else 1) =
        2 * (Finset.univ.filter fun y : Fin M => ¬ f y.val = b).card +
          (Finset.univ.filter fun y : Fin M => f y.val = b).card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have h1 :
        (Finset.univ.filter fun y : Fin M => f y.val ≠ b) =
          (Finset.univ.filter fun y : Fin M => ¬ f y.val = b) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    have h2 :
        (Finset.univ.filter fun y : Fin M => ¬ f y.val ≠ b) =
          (Finset.univ.filter fun y : Fin M => f y.val = b) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
    rw [h1, h2, Nat.mul_comm _ 2]
  omega

private lemma chernoff_majority_bound (M k : ℕ) (f : ℕ → Bool) (b : Bool)
    (hgood : 2 * M ≤ 3 * (Finset.univ.filter fun r : Fin M => f r.val = b).card) :
    3 * 9 ^ k *
      ((Finset.univ : Finset (Fin (2 * k + 1) → Fin M)).filter fun r =>
        decide (k < (Finset.univ.filter fun i => f (r i).val = true).card) ≠ b).card
      ≤ 2 * 8 ^ k * M ^ (2 * k + 1) := by
  let w : Fin M → ℕ := fun y => if f y.val ≠ b then 2 else 1
  let E : Finset (Fin (2 * k + 1) → Fin M) :=
    Finset.univ.filter fun r =>
      decide (k < (Finset.univ.filter fun i => f (r i).val = true).card) ≠ b
  have hlow : E.card * 2 ^ (k + 1) ≤ ∑ r : Fin (2 * k + 1) → Fin M, ∏ i, w (r i) := by
    calc
      E.card * 2 ^ (k + 1)
          = ∑ _r ∈ E, 2 ^ (k + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ E, ∏ i : Fin (2 * k + 1), w (r i) := by
            apply Finset.sum_le_sum
            intro r hr
            have hbad :
                k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val ≠ b).card :=
              (majority_disagree_iff f b r).mp (Finset.mem_filter.mp hr).2
            rw [show (∏ i : Fin (2 * k + 1), w (r i)) =
                  2 ^ (Finset.univ.filter fun i : Fin (2 * k + 1) => f (r i).val ≠ b).card from
                prod_weight_eq_two_pow f b r]
            exact Nat.pow_le_pow_of_le (by omega) hbad
      _ ≤ ∑ r ∈ (Finset.univ : Finset (Fin (2 * k + 1) → Fin M)), ∏ i, w (r i) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
            intro _ _ _
            exact Nat.zero_le _
  have hprod :
      (∑ y : Fin M, w y) ^ (2 * k + 1) = ∑ r : Fin (2 * k + 1) → Fin M, ∏ i, w (r i) := by
    rw [Finset.sum_pow' (Finset.univ : Finset (Fin M)) w (2 * k + 1), Fintype.piFinset_univ]
  have hstep :
      3 ^ (2 * k + 1) * (E.card * 2 ^ (k + 1)) ≤ 4 ^ (2 * k + 1) * M ^ (2 * k + 1) := by
    calc
      3 ^ (2 * k + 1) * (E.card * 2 ^ (k + 1))
          ≤ 3 ^ (2 * k + 1) * (∑ y : Fin M, w y) ^ (2 * k + 1) := by
            rw [hprod]
            exact Nat.mul_le_mul_left _ hlow
      _ = (3 * ∑ y : Fin M, w y) ^ (2 * k + 1) := by
            rw [← Nat.mul_pow]
      _ ≤ (4 * M) ^ (2 * k + 1) := by
            exact Nat.pow_le_pow_left (sum_weight_single f b hgood) (2 * k + 1)
      _ = 4 ^ (2 * k + 1) * M ^ (2 * k + 1) := by
            rw [Nat.mul_pow]
  have h3 : 3 ^ (2 * k + 1) = 3 * 9 ^ k := by
    calc
      3 ^ (2 * k + 1) = 3 ^ (2 * k) * 3 := Nat.pow_succ 3 (2 * k)
      _ = (3 ^ 2) ^ k * 3 := by rw [Nat.pow_mul]
      _ = 9 ^ k * 3 := by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]
      _ = 3 * 9 ^ k := Nat.mul_comm _ _
  have h4 : 4 ^ (2 * k + 1) = 2 * 8 ^ k * 2 ^ (k + 1) := by
    calc
      4 ^ (2 * k + 1) = (2 ^ 2) ^ (2 * k + 1) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      _ = 2 ^ (2 * (2 * k + 1)) := by rw [← Nat.pow_mul]
      _ = 2 ^ (1 + 3 * k + (k + 1)) := by congr 1; omega
      _ = 2 ^ 1 * 2 ^ (3 * k) * 2 ^ (k + 1) := by rw [Nat.pow_add, Nat.pow_add]
      _ = 2 * (2 ^ 3) ^ k * 2 ^ (k + 1) := by rw [Nat.pow_one, Nat.pow_mul]
      _ = 2 * 8 ^ k * 2 ^ (k + 1) := by rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
  have hcancel :
      (3 * 9 ^ k * E.card) * 2 ^ (k + 1) ≤ (2 * 8 ^ k * M ^ (2 * k + 1)) * 2 ^ (k + 1) := by
    calc
      (3 * 9 ^ k * E.card) * 2 ^ (k + 1)
          = 3 ^ (2 * k + 1) * (E.card * 2 ^ (k + 1)) := by rw [h3]; ring
      _ ≤ 4 ^ (2 * k + 1) * M ^ (2 * k + 1) := hstep
      _ = (2 * 8 ^ k * M ^ (2 * k + 1)) * 2 ^ (k + 1) := by rw [h4]; ring
  exact Nat.le_of_mul_le_mul_right hcancel (Nat.two_pow_pos (k + 1))

private lemma exp_decay_strict (n : ℕ) :
    2 ^ (n + 2) * (2 * 8 ^ (6 * n + 9)) < 3 * 9 ^ (6 * n + 9) := by
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    have hL :
        2 ^ (n + 1 + 2) * (2 * 8 ^ (6 * (n + 1) + 9)) =
          (2 * 8 ^ 6) * (2 ^ (n + 2) * (2 * 8 ^ (6 * n + 9))) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega,
          show 6 * (n + 1) + 9 = (6 * n + 9) + 6 by omega,
          Nat.pow_add, Nat.pow_add, Nat.pow_one]
      ring
    have hR :
        3 * 9 ^ (6 * (n + 1) + 9) = 9 ^ 6 * (3 * 9 ^ (6 * n + 9)) := by
      rw [show 6 * (n + 1) + 9 = (6 * n + 9) + 6 by omega, Nat.pow_add]
      ring
    rw [hL, hR]
    calc
      (2 * 8 ^ 6) * (2 ^ (n + 2) * (2 * 8 ^ (6 * n + 9)))
          ≤ 9 ^ 6 * (2 ^ (n + 2) * (2 * 8 ^ (6 * n + 9))) := by
            exact Nat.mul_le_mul_right _ (by norm_num)
      _ < 9 ^ 6 * (3 * 9 ^ (6 * n + 9)) := by
            exact Nat.mul_lt_mul_of_pos_left ih (by norm_num)

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R3.H1 := by
  intro m n f b hgood
  have hgoodFin :
      2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r : Fin (2 ^ m) => f r.val = b).card := by
    rw [card_filter_fin_eq_range (2 ^ m) (fun r => f r = b)]
    exact hgood
  set k := 6 * n + 9
  have hch := chernoff_majority_bound (2 ^ m) k f b hgoodFin
  have hMpos : 0 < (2 ^ m) ^ (2 * k + 1) :=
    Nat.pow_pos_iff.mpr (Or.inl (Nat.two_pow_pos m))
  have hmul :
      (3 * 9 ^ k) * (2 ^ (n + 2) *
        ((Finset.univ : Finset (Fin (2 * k + 1) → Fin (2 ^ m))).filter fun r =>
          decide (k < (Finset.univ.filter fun i => f (r i).val = true).card) ≠ b).card)
      < (3 * 9 ^ k) * (2 ^ m) ^ (2 * k + 1) := by
    calc
      (3 * 9 ^ k) * (2 ^ (n + 2) *
          ((Finset.univ : Finset (Fin (2 * k + 1) → Fin (2 ^ m))).filter fun r =>
            decide (k < (Finset.univ.filter fun i => f (r i).val = true).card) ≠ b).card)
          = 2 ^ (n + 2) * (3 * 9 ^ k *
              ((Finset.univ : Finset (Fin (2 * k + 1) → Fin (2 ^ m))).filter fun r =>
                decide (k < (Finset.univ.filter fun i => f (r i).val = true).card) ≠ b).card) := by
            ring
      _ ≤ 2 ^ (n + 2) * (2 * 8 ^ k * (2 ^ m) ^ (2 * k + 1)) := by
            exact Nat.mul_le_mul_left _ hch
      _ = (2 ^ (n + 2) * (2 * 8 ^ k)) * (2 ^ m) ^ (2 * k + 1) := by
            ring
      _ < (3 * 9 ^ k) * (2 ^ m) ^ (2 * k + 1) := by
            exact Nat.mul_lt_mul_of_pos_right (exp_decay_strict n) hMpos
  exact Nat.lt_of_mul_lt_mul_left hmul
