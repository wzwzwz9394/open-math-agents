import FormalConjectures.ErdosProblems.«1028»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60665484bc192436a91dd85aa4a9d32f23a261c2/proofs/Erdos1028.erdos_1028.variants.erdos_spencer.lean (via LTS Wiki)
-- Source: https://users.renyi.hu/~p_erdos/1971-05.pdf

/-!
Erdős–Spencer. Keep the four separated cuts from the previous proof,
but take moments of the actual weighted score for each column. The
last coefficient just permutes the two summands in the recursion.
For u=|t| and r=√k, the estimate with 4 instead of 8 follows from
u⁴ − 4r²u² + 4r³u = (u(u−2r))² + 4ur(u−r)².
-/

open Filter Finset
open scoped BigOperators Asymptotics

private def OMA.signScore {k : ℕ} (f : ℕ → ℕ → ℝ) (s : Fin k → Bool) (y : ℕ) : ℝ :=
  ∑ i, if s i then f (i.val+1) y else -f (i.val+1) y

private lemma OMA.sumSignSumSucc (k : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (y : ℕ) (F : ℝ → ℝ) :
    (∑ s : Fin (k + 1) → Bool, F (OMA.signScore f s y)) =
      ∑ s : Fin k → Bool, (F (OMA.signScore f s y + 1) + F (OMA.signScore f s y - 1)) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rcases hf (k+1) y with h | h <;>
    simp [Fin.snocEquiv, OMA.signScore, Fin.sum_univ_castSucc, h, sub_eq_add_neg, add_comm]

private lemma OMA.signSumMoments (k : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (y : ℕ) :
    (∑ s : Fin k → Bool, (OMA.signScore f s y) ^ 2) = (2 : ℝ) ^ k * k ∧
      (∑ s : Fin k → Bool, (OMA.signScore f s y) ^ 4) ≤ 3 * (2 : ℝ) ^ k * (k : ℝ) ^ 2 := by
  induction k with
  | zero =>
    simp [OMA.signScore]
  | succ k ih =>
    have hcard (a : ℝ) : (∑ _ : Fin k → Bool, a) = (2 : ℝ) ^ k * a := by
      simp
    constructor
    · rw [OMA.sumSignSumSucc k f hf y (fun t => t ^ 2)]
      simp_rw [show ∀ t : ℝ, (t + 1) ^ 2 + (t - 1) ^ 2 = 2 * t ^ 2 + 2 by
        intro t; ring]
      rw [sum_add_distrib, ← mul_sum, ih.1, hcard, pow_succ]
      push_cast
      ring
    · rw [OMA.sumSignSumSucc k f hf y (fun t => t ^ 4)]
      simp_rw [show ∀ t : ℝ, (t + 1) ^ 4 + (t - 1) ^ 4 = 2 * t ^ 4 + 12 * t ^ 2 + 2 by
        intro t; ring]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ih.1, hcard, pow_succ]
      push_cast
      have hp : (0 : ℝ) ≤ 2 ^ k := by positivity
      have hk : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_nonneg hp hk]

private lemma OMA.signSumAbsolute (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℝ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (y : ℕ) :
    (2 : ℝ) ^ k * Real.sqrt k ≤ 4 * ∑ s : Fin k → Bool, |OMA.signScore f s y| := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hr := Real.sqrt_pos.2 hkr
  have hrsq := Real.sq_sqrt hkr.le
  set r := Real.sqrt k
  have hpoint (t : ℝ) : 4 * (k : ℝ) * t ^ 2 ≤ 4 * k * r * |t| + t ^ 4 := by
    have ha := abs_nonneg t
    rw [← hrsq, show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t]
    nlinarith [mul_nonneg (mul_nonneg ha hr.le) (sq_nonneg (|t| - r)), sq_nonneg (|t| * (|t| - 2 * r))]
  have hs := sum_le_sum (s := univ) (fun s _ => hpoint (OMA.signScore (k := k) f s y))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  obtain ⟨h2, h4⟩ := OMA.signSumMoments k f hf y
  rw [h2] at hs
  apply (mul_le_mul_iff_right₀ (mul_pos hkr hr)).mp
  rw [show (k : ℝ) * r * (2 ^ k * r) = 2 ^ k * k * r ^ 2 by ring, hrsq]
  linarith

private lemma OMA.existsLargeScore (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℝ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (B : Finset ℕ) :
    ∃ s : Fin k → Bool, (B.card : ℝ) * Real.sqrt k ≤ 4 * ∑ y ∈ B, |OMA.signScore f s y| := by
  obtain ⟨s, -, h⟩ := exists_le_of_sum_le univ_nonempty (show ∑ _ : Fin k → Bool, (B.card : ℝ) * √k ≤
      ∑ s, 4 * ∑ y ∈ B, |OMA.signScore f s y| by
      rw [← mul_sum, ← mul_sum, sum_comm]
      have hb := sum_le_sum (s := B) fun y _ => OMA.signSumAbsolute k hk f hf y
      simp only [← mul_sum, sum_const, nsmul_eq_mul] at hb
      simpa [mul_left_comm, mul_assoc] using hb)
  exact ⟨s, h⟩

namespace DiscrepancySpencer
private def signed (f : ℕ → ℕ → ℝ) (X : Finset ℕ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y

private def cross (f : ℕ → ℕ → ℝ) (A B : Finset ℕ) : ℝ :=
  ∑ y ∈ B, ∑ x ∈ A, f x y

/-- On separated sets, the cross term always uses the first set as its first coordinate. -/
private lemma signed_union (f : ℕ → ℕ → ℝ) (A B : Finset ℕ)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    signed f (A ∪ B) = signed f A + signed f B + cross f A B := by
  have hdisj : Disjoint A B := disjoint_left.2 fun x hx hy => (hsep x hx x hy).false
  unfold signed cross
  rw [sum_union hdisj, sum_comm (s := B) (t := A), add_right_comm, ← sum_add_distrib]
  congr 1 <;> refine sum_congr rfl fun x hx => ?_ <;> rw [filter_union]
  · rw [filter_eq_self.2 (hsep x hx)]
    exact sum_union (hdisj.mono_left (filter_subset _ _))
  · rw [filter_eq_empty_iff.2 fun y hy hxy => (hsep y hy x hx).not_gt hxy, empty_union]

private lemma largeDiscrepancy (f : ℕ → ℕ → ℝ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (n : ℕ) (hn : 2 ≤ n) (m : ℝ)
    (hm : ∀ X ⊆ Icc 1 n, |signed f X| ≤ m) :
    (n : ℝ) * Real.sqrt n ≤ 64 * m := by
  classical
  let k := n / 2
  let B := Icc (k + 1) n
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨s, hs⟩ := OMA.existsLargeScore k hk f hf B
  let e : Fin k ↪ ℕ := ⟨(·.val + 1), fun i j h => Fin.ext (Nat.succ_injective h)⟩
  let Ap : Finset ℕ := (univ.filter fun i : Fin k => s i).map e
  let An : Finset ℕ := (univ.filter fun i : Fin k => ¬ s i).map e
  let Bp := B.filter fun y => 0 ≤ OMA.signScore f s y
  let Bn := B.filter fun y => ¬ 0 ≤ OMA.signScore f s y
  have hmap (I : Finset (Fin k)) : I.map e ⊆ Icc 1 k := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact mem_Icc.2 ⟨Nat.le_add_left 1 _, i.isLt⟩
  have hAp : Ap ⊆ Icc 1 k := hmap _
  have hAn : An ⊆ Icc 1 k := hmap _
  have hBp : Bp ⊆ B := filter_subset _ _
  have hBn : Bn ⊆ B := filter_subset _ _
  have hsep {A C : Finset ℕ} (hA : A ⊆ Icc 1 k) (hC : C ⊆ B) :
      ∀ x ∈ A, ∀ y ∈ C, x < y := by
    intro x hx y hy
    exact ((mem_Icc.mp (hA hx)).2).trans_lt (mem_Icc.mp (hC hy)).1
  have hmem {A C : Finset ℕ} (hA : A ⊆ Icc 1 k) (hC : C ⊆ B) :
      A ∪ C ⊆ Icc 1 n :=
    union_subset (hA.trans (Icc_subset_Icc_right (Nat.div_le_self n 2)))
      (hC.trans (Icc_subset_Icc (by omega) le_rfl))
  have hrows (C : Finset ℕ) :
      cross f Ap C - cross f An C = ∑ y ∈ C, OMA.signScore f s y := by
    unfold cross
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [Ap, An, sum_map, sum_filter, ← sum_sub_distrib,
      OMA.signScore]
    refine sum_congr rfl fun i _ => ?_
    change ((if s i then f (i.val + 1) y else 0) -
      (if ¬s i then f (i.val + 1) y else 0)) = if s i then f (i.val+1) y else -f (i.val+1) y
    cases s i <;> simp
  have hcols :
      (∑ y ∈ Bp, OMA.signScore f s y) - (∑ y ∈ Bn, OMA.signScore f s y) =
        ∑ y ∈ B, |OMA.signScore f s y| := by
    simp only [Bp, Bn, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [abs_of_nonneg, abs_of_nonpos, le_of_not_ge, *]
  have hsize : (n : ℝ) ≤ 2 * B.card := by
    exact_mod_cast (show n ≤ 2 * B.card by simp [B, k]; omega)
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt k :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact_mod_cast (show n ≤ 4 * k by dsimp [k]; omega)⟩
  linarith only [mul_le_mul hsize hsqrt (Real.sqrt_nonneg _) (by positivity), hs,
    signed_union f Ap Bp (hsep hAp hBp), signed_union f Ap Bn (hsep hAp hBn),
    signed_union f An Bp (hsep hAn hBp), signed_union f An Bn (hsep hAn hBn),
    hrows Bp, hrows Bn, hcols, (abs_le.1 (hm _ (hmem hAp hBp))).2,
    (abs_le.1 (hm _ (hmem hAp hBn))).1, (abs_le.1 (hm _ (hmem hAn hBp))).1,
    (abs_le.1 (hm _ (hmem hAn hBn))).2]

private lemma admissible_nonempty (n : ℕ) :
    {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Icc 1 n, Erdos1028.imbalance f X ≤ (m : ℤ)}.Nonempty := by
  refine ⟨n * n, fun _ _ => 1, fun _ _ => .inl rfl, fun X hX => ?_⟩
  have h := card_le_card hX
  simp [Erdos1028.imbalance] at *
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (sum_le_card_nsmul X _ _ fun x _ => card_filter_le X _).trans (Nat.mul_le_mul h h)

end DiscrepancySpencer

open DiscrepancySpencer in
theorem OMA.solution : type_of% @Erdos1028.erdos_1028.variants.erdos_spencer := by
  apply Asymptotics.IsBigO.of_bound 64
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  obtain ⟨f, hf, hm⟩ := Nat.sInf_mem (admissible_nonempty n)
  have hlarge := largeDiscrepancy (fun x y => (f x y : ℝ)) (fun x y => by rcases hf x y with h | h <;> simp [h]) n hn
    (Erdos1028.H n) fun X hX => by
      unfold signed
      simp only [← Int.cast_sum, ← Int.cast_abs]
      exact_mod_cast hm X hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  exact hlarge
