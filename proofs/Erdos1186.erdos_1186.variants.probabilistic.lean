import FormalConjectures.ErdosProblems.«1186»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34f69d9876fcc6a82b0a5b63904e9734ea2af910/proofs/Erdos1186.erdos_1186.variants.probabilistic.lean (via LTS Wiki)
-- Source: https://www.renyi.hu/~p_erdos/1980-03.pdf#page=5 (7)

/-!
Erdős (1980), p. 93, equation (7). The incumbent proof at Left to Solve
counts monochromatic progressions by summing over colourings. Here we
represent a colouring by its red set. For fixed progression T the two
monochromatic events are intervals of subsets. For a fixed starting point
a there are at most ⌊(n−a)/(k−1)⌋ possible common differences.
-/

open Finset Filter Erdos1186

private def colour (s : Finset ℕ) (x : ℕ) := decide (x ∈ s)

private lemma mono_card {k n a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (h : a + (k - 1) * d ≤ n) :
    #{s ∈ (Icc 1 n).powerset | ∀ i < k, colour s (a + i*d) = colour s a} * 2^k ≤
      2 * #((Icc 1 n).powerset) := by
  let U := Icc 1 n
  let T := (range k).image fun i => a + i*d
  have sub : T ⊆ U := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have := Nat.mul_le_mul_right d (show i ≤ k - 1 by have := mem_range.1 hi; omega)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have size : #T = k := by
    unfold T
    rw [card_image_of_injective _ fun i j e =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e), card_range]
  refine (Nat.mul_le_mul_right _ ((card_le_card (t := Icc T U ∪ (U \ T).powerset)
    ?_).trans (card_union_le ..))).trans ?_
  · intro s hs
    obtain ⟨hs, hc⟩ := mem_filter.1 hs
    have hsub := mem_powerset.1 hs
    have same : ∀ x ∈ T, x ∈ s ↔ a ∈ s := by
      simpa [T, colour, decide_eq_decide] using hc
    by_cases b : a ∈ s
    · exact mem_union.2 (.inl (mem_Icc.2 ⟨fun x hx => (same x hx).2 b, hsub⟩))
    exact mem_union.2 (.inr (mem_powerset.2 fun x hx =>
      mem_sdiff.2 ⟨hsub hx, fun ht => b ((same x ht).1 hx)⟩))
  · rw [card_Icc_finset sub, card_powerset, card_sdiff_of_subset sub, ← two_mul,
      mul_assoc, ← pow_add, ← size, Nat.sub_add_cancel (card_le_card sub), card_powerset]

private def aps (m n : ℕ) := {p ∈ Icc 1 n ×ˢ Icc 1 n | p.1 + m*p.2 ≤ n}

private lemma aps_card (m n : ℕ) (hm : 0 < m) : #(aps m n) * m * 2 ≤ n*n := by
  have H : #(aps m n) * m ≤ ∑ a ∈ Icc 1 n, (n - a) := by
    rw [aps, card_filter, sum_product, sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [← card_filter]
    refine (Nat.mul_le_mul_right m (card_le_card (t := Icc 1 ((n-a)/m)) ?_)).trans ?_
    · intro d hd
      obtain ⟨hd, h⟩ := mem_filter.1 hd
      refine mem_Icc.2 ⟨(mem_Icc.1 hd).1, (Nat.le_div_iff_mul_le hm).2 ?_⟩
      change a + m*d ≤ n at h
      rw [mul_comm]
      omega
    · simpa using Nat.div_mul_le_self (n-a) m
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel] at H
  simp_rw [← Nat.sub_sub] at H
  rw [sum_range_reflect (fun i => i) n] at H
  exact (Nat.mul_le_mul_right 2 H).trans (by
    rw [sum_range_id_mul_two]
    exact Nat.mul_le_mul_left n (Nat.sub_le ..))

theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.probabilistic := by
  intro k hk
  unfold δ
  have hm : 0 < k - 1 := by omega
  refine liminf_le_of_le ⟨0, eventually_map.2 (.of_forall fun _ => by positivity)⟩
    fun b hb => ?_
  obtain ⟨n, hb, hn⟩ := (hb.and (eventually_gt_atTop 0)).exists
  let U := (Icc 1 n).powerset
  let A := aps (k-1) n
  have H : minMonoCount k n * 2^k ≤ #A * 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < #U from card_pos.2 (powerset_nonempty _))
    rw [← mul_assoc, mul_comm (#U) (#A * 2), mul_assoc (#A)]
    refine (Nat.mul_le_mul_right _ (card_nsmul_le_sum U
      (fun s => monoCount k n (colour s)) _ fun s _ => minMonoCount_le k n (colour s))).trans ?_
    simp only [monoCount, ← filter_filter, card_filter]
    rw [sum_comm, sum_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    simp at hp
    rw [← card_filter]
    exact mono_card hp.1.1.1 hp.1.2.1 hp.2
  have K := Nat.mul_le_mul_right (k-1) H
  rw [mul_right_comm (#A)] at K
  refine hb.trans ?_
  have e : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq,
    ← mul_assoc, mul_right_comm]
  exact_mod_cast K.trans (aps_card _ _ hm)
