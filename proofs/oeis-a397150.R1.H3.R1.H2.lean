import OMAReductions.R_oeis_a397150_R1_H3_R1

section

open OMA.S_oeis_a397150 Filter Set
open scoped Topology

private theorem longer (m : ℕ) : ∃ t : List ℕ, t ≠ [] ∧ block (m+1) = block m ++ t := by
  unfold block
  rw [List.range'_1_concat, List.flatMap_append]
  refine ⟨_, ?_, rfl⟩
  simp only [List.flatMap_singleton]
  rw [show 2 + m - 1 = m+1 by omega, List.range'_succ, List.flatMap_cons]
  simp [cfList, cfAux]

private theorem increasing : StrictMono (fun m => (block m).length) :=
  strictMono_nat_of_lt_succ fun m => by
    obtain ⟨t, ht, he⟩ := longer m
    simp [he, List.length_pos_iff, ht]

private theorem nextDigit (n : ℕ) : ∃ a : ℕ, 0 < a ∧ s (n+1) = s n ++ [a] := by
  have pos (f p q : ℕ) (h : q ≤ p) : ∀ a ∈ cfAux f p q, 0 < a := by
    induction f generalizing p q with
    | zero => simp [cfAux]
    | succ f ih =>
      rw [cfAux]
      split_ifs with hq
      · simp
      exact List.forall_mem_cons.2 ⟨Nat.div_pos h (by omega), ih q _ (Nat.mod_lt p (by omega)).le⟩
  have h : n < (block (n+1+2)).length := (by omega : n < n+3).trans_le (increasing.id_le _)
  refine ⟨(block (n+1+2))[n], ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 (List.getElem_mem h)
    obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.1 hi
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.1 hj
    exact pos _ i _ (by omega) _ hj'
  · unfold s
    rw [List.take_succ_eq_append_getElem h]
    congr 1
    obtain ⟨t, -, ht⟩ := longer (n+2)
    rw [ht, List.take_append_of_le_length]
    exact (by omega : n ≤ n+2).trans (increasing.id_le _)

private theorem nonnegEv : ∀ l : List ℕ, 0 ≤ ev l
  | [] | [_] => by simp [ev]
  | x :: y :: l => by have := nonnegEv (y :: l); simp [ev]; positivity

private theorem evStep (a : ℕ) (l : List ℕ) :
    (ev (0 :: a :: l) : ℝ) = 1 / ((a : ℝ) + ev (0 :: l)) := by
  cases l <;> simp [ev]

private noncomputable def val (n : ℕ) (l : List ℕ) : ℝ := ev ((0 :: s n) ++ l)

private theorem matrixRep (n : ℕ) : ∃ p r q d : ℤ,
    1 ≤ q ∧ 0 ≤ d ∧ n + 1 ≤ q + d ∧ |p*d-r*q| = 1 ∧
    ∀ l, val n l = (p + r * ev (0 :: l)) / (q + d * ev (0 :: l)) := by
  induction n with
  | zero => exact ⟨0, 1, 1, 0, by simp [val, s]⟩
  | succ n ih =>
    obtain ⟨p,r,q,d,hq,hd,hs,hdet,he⟩ := ih
    obtain ⟨a,ha,hsn⟩ := nextDigit n
    have : q ≤ q * a := le_mul_of_one_le_right (by omega) (by omega)
    refine ⟨p*a+r, p, q*a+d, q, by omega, by omega, by omega,
      by rw [← hdet, ← abs_neg]; ring_nf, fun l => ?_⟩
    have := nonnegEv (0 :: l)
    rw [show val (n+1) l = val n (a :: l) by simp [val, hsn], he, evStep]
    push_cast
    field_simp
    ring

private noncomputable def X (n : ℕ) : ℝ := ev (0 :: s n)
private theorem xval (n : ℕ) : X n = val n [] := by simp [X, val]
private noncomputable def Y (n : ℕ) := val n [1]

private theorem ends (n : ℕ) : ∃ p q d : ℤ, 1 ≤ q ∧ 0 ≤ d ∧ n + 1 ≤ q + d ∧ X n = p / q ∧
    |X n - Y n| = 1 / (q * (q + d)) := by
  obtain ⟨p,r,q,d,hq,hd,hs,hdet,he⟩ := matrixRep n
  have hx : X n = p / q := by simp [xval, he, ev]
  refine ⟨p,q,d,hq,hd,hs,hx,?_⟩
  rw [hx, show Y n = (p + r) / (q + d) by simp [Y, he, ev],
    div_sub_div _ _ (by positivity) (by positivity), abs_div]
  congr 1
  · norm_cast
    rw [← hdet]
    ring_nf
  · exact abs_of_pos (by positivity)

private theorem width (n : ℕ) : 0 < |X n - Y n| ∧ |X n - Y n| ≤ 1 / (n + 1) := by
  obtain ⟨p,q,d,hq,hd,hs,-,hw⟩ := ends n
  rw [hw]
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
    ((by exact_mod_cast hs : (n:ℝ) + 1 ≤ q + d).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)))⟩

private theorem nextInside (n : ℕ) (l : List ℕ) :
    val (n+1) l ∈ uIcc (Y n) (X n) ∧ val (n+1) l ≠ X n := by
  obtain ⟨p,r,q,d,hq,hd,-,-,he⟩ := matrixRep n
  obtain ⟨a,ha,hsn⟩ := nextDigit n
  have hl : (0 : ℝ) ≤ ev (0 :: l) := by exact_mod_cast nonnegEv _
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨t, ht, h0, h1⟩ : ∃ t : ℝ, ev (0 :: a :: l) = t ∧ 0 < t ∧ t ≤ 1 :=
    ⟨_, rfl, by rw [evStep]; positivity, by rw [evStep, div_le_one (by positivity)]; linarith⟩
  have hq' : (0 : ℝ) < q := by positivity
  obtain ⟨u, hu0, hu1, diff⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ X n - val (n+1) l = (X n - Y n) * u :=
    ⟨t * (q + d) / (q + d * t), by positivity, by rw [div_le_one (by positivity)]; nlinarith,
      by rw [show val (n+1) l = val n (a :: l) by simp [val, hsn], he, ht,
        show X n = p / q by simp [xval, he, ev], show Y n = (p + r) / (q + d) by simp [Y, he, ev]]
         field_simp; ring⟩
  refine ⟨?_, fun h => abs_pos.1 (width n).1 (by nlinarith)⟩
  rw [mem_uIcc]
  rcases le_total (X n) (Y n) with h | h <;> [right; left] <;> constructor <;> nlinarith

private theorem irrationalLimit (z : ℝ) (hz : ∀ n, z ∈ uIcc (Y n) (X n)) : Irrational z := by
  rintro ⟨r, rfl⟩
  have eq (n : ℕ) (hn : r.den ≤ n) : (r : ℝ) = X n := by
    obtain ⟨p,q,d,hq,hd,hs,hx,hw⟩ := ends n
    have h := abs_sub_right_of_mem_uIcc (hz n)
    rw [hw, hx, Rat.cast_def, div_sub_div _ _ (by positivity) (by positivity), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < q * r.den),
      div_le_div_iff₀ (by positivity) (by positivity)] at h
    have hA : |(p : ℝ) * r.den - q * r.num| < 1 := lt_of_mul_lt_mul_right
      (h.trans_lt (by gcongr; exact_mod_cast (by omega : (r.den : ℤ) < q + d))) (by positivity)
    rw [hx, Rat.cast_def, div_eq_div_iff (by positivity) (by positivity)]
    have := Int.abs_lt_one_iff.1 (by exact_mod_cast hA : |p * r.den - q * r.num| < 1)
    exact_mod_cast (by linarith : r.num * q = p * r.den)
  exact (nextInside r.den []).2 (by rw [← xval, ← eq (r.den+1) (by omega), eq _ le_rfl])

theorem OMA.solution : OMA.R_oeis_a397150_R1_H3_R1.H2 := by
  have nest (n : ℕ) : uIcc (Y (n+1)) (X (n+1)) ⊆ uIcc (Y n) (X n) :=
    uIcc_subset_uIcc (nextInside n [1]).1 (xval (n+1) ▸ (nextInside n []).1)
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ nest (fun _ => nonempty_uIcc) isCompact_uIcc (fun _ => isCompact_uIcc.isClosed)
  have inside := mem_iInter.mp hz
  have small (n : ℕ) : |X n - Y n| ≤ 1 := (width n).2.trans (div_le_self (by norm_num) (by simp))
  exact ⟨increasing, monotone_nat_of_le_succ fun n => div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log (width _).1 (abs_sub_le_of_uIcc_subset_uIcc (nest n))))
      (by positivity),
    fun n => div_nonneg (neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) (small n))) (by positivity),
    z, irrationalLimit z inside,
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm
      (fun n => (abs_sub_right_of_mem_uIcc (inside n)).trans (width n).2)
      tendsto_one_div_add_atTop_nhds_zero_nat),
    fun n => ⟨mt (congrArg Rat.cast) (sub_ne_zero.1 (abs_pos.1 (width n).1)), small n,
      by rw [uIcc_comm]; exact inside n⟩⟩

end
