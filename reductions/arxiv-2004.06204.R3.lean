import OMAStatements.S_arxiv_2004_06204

/-!
# A sparse recurrence and one-sided correlations along powers of two

H1 is the coefficient form of the eighth-section identity in R1
(PR #181455). Over F₂ multiply the section by Euler(q)^3, whose
support is triangular by Jacobi. The result is Euler(q^24) by
Frobenius, giving the two pentagonal branches below. At zero they
are counted only once.

H2 concerns only a binary recurrence. Rotate its first N signs
cyclically by the first K powers of two. In each row of the Gram
matrix we ask for an upper bound N on the sum of the off-diagonal
entries. Individual correlations need not tend to zero. For
example, vanishing normalized correlations at every fixed difference
of two powers of two would suffice, since K is fixed before N grows.

The proof uses the exact cyclic sums, avoiding any endpoint error.
The squared mean of the signs is eventually at most 2/K.
-/

namespace OMA.R_arxiv_2004_06204_R3

open OMA.S_arxiv_2004_06204 Filter Finset

private theorem energy {K N : ℕ} (v : Fin K → Fin N → ℝ) (S : ℝ)
    (unit : ∀ i m, v i m * v i m = 1)
    (mass : ∀ i, ∑ m, v i m = S)
    (rows : ∀ i, (∑ j ∈ univ.erase i, ∑ m, v i m * v j m) ≤ (N : ℝ)) :
    ((K : ℝ) * S)^2 ≤ (N : ℝ) * (K * ((N : ℝ) + N)) := by
  let g := fun m => ∑ i, v i m
  have total : ∑ m, g m = (K : ℝ) * S := by
    unfold g
    rw [sum_comm]
    simp [mass, nsmul_eq_mul]
  have bound : ∑ m, g m ^ 2 ≤ (K : ℝ) * ((N : ℝ) + N) := by
    calc
      _ = ∑ i, ∑ j, ∑ m, v i m * v j m := by
        simp only [g, sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
      _ ≤ ∑ _i : Fin K, ((N : ℝ) + N) := by
        apply sum_le_sum
        intro i _
        rw [← add_sum_erase _ _ (mem_univ i)]
        exact add_le_add (by simp [unit]) (rows i)
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1 : ℝ)) g
  have h : (∑ m, g m)^2 ≤ (N : ℝ) * ∑ m, g m ^ 2 := by simpa using cs
  rw [total] at h
  exact h.trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))

private theorem small_bias (k n c ε : ℝ) (hk : 0 < k) (hn : 0 < n) (he : 0 < ε)
    (size : 2 < k * (2*ε)^2)
    (h : (k * (2*c-n))^2 ≤ n * (k * (n+n))) :
    dist (c / n) (1 / 2) < ε := by
  have hsq : (2*c-n)^2 < (2*ε*n)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg k)
    calc
      _ = (k * (2*c-n))^2 := by ring
      _ ≤ _ := h
      _ = 2 * (k*n^2) := by ring
      _ < k * (2*ε)^2 * (k*n^2) := mul_lt_mul_of_pos_right size (by positivity)
      _ = _ := by ring
  have ha := sq_lt_sq.mp hsq
  rw [abs_of_pos (show 0 < 2*ε*n by positivity), abs_lt] at ha
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ hn).mpr
    linarith [ha.1]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ hn).mpr
    linarith [ha.2]

def H1 : Prop :=
  let u := fun m : ℕ => (a (8*m+7) : ZMod 2)
  (∀ n : ℕ,
      (∑ j ∈ range (n+1), if j*(j+1)/2 ≤ n then u (n-j*(j+1)/2) else 0) =
        (((range (n+1)).filter (fun j =>
          n = 12*j*(3*j-1) ∨ n = 12*j*(3*j+1))).card : ZMod 2))

def H2 : Prop :=
  ∀ u : ℕ → ZMod 2,
    (∀ n : ℕ,
      (∑ j ∈ range (n+1), if j*(j+1)/2 ≤ n then u (n-j*(j+1)/2) else 0) =
        (((range (n+1)).filter (fun j =>
          n = 12*j*(3*j-1) ∨ n = 12*j*(3*j+1))).card : ZMod 2)) →
    ∀ K : ℕ, 0 < K → ∀ᶠ N : ℕ in atTop,
      let f := fun m : Fin N => (if u m.val = 1 then (2 : ℝ) else 0) - 1
      let v := fun (i : Fin K) (m : Fin N) => f ((finRotate N ^ (2^i.val : ℕ)) m)
      ∀ i : Fin K, (∑ j ∈ univ.erase i, ∑ m : Fin N, v i m * v j m) ≤ (N : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_06204.main := by
  intro recur corr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (2*ε)^2)
  have hk : 0 < (K : ℝ) := lt_trans (show 0 < 2 / (2*ε)^2 by positivity) hK
  have size := (div_lt_iff₀ (show 0 < (2*ε)^2 by positivity)).mp hK
  let u := fun m : ℕ => (a (8*m+7) : ZMod 2)
  filter_upwards [corr u recur K (by exact_mod_cast hk), eventually_gt_atTop 0] with N hN hn
  let s := fun m : ℕ => (if u m = 1 then (2 : ℝ) else 0) - 1
  let v := fun (i : Fin K) (m : Fin N) => s (((finRotate N ^ (2^i.val : ℕ)) m).val)
  apply small_bias K N _ ε hk (by exact_mod_cast hn) he size
  apply energy v
  · intro i m
    unfold v s
    split <;> norm_num
  · intro i
    unfold v
    rw [Equiv.sum_comp (finRotate N ^ (2^i.val : ℕ)) (fun m : Fin N => s m.val),
      Fin.sum_univ_eq_sum_range s N]
    simp only [s, u, ZMod.natCast_eq_one_iff_odd, sum_sub_distrib, ← sum_filter]
    simp [mul_comm, nsmul_eq_mul]
  · exact hN

end OMA.R_arxiv_2004_06204_R3
