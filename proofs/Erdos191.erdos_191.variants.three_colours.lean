import FormalConjectures.ErdosProblems.«191»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3661deef36595d7bca3e97f1b98ee8160d42088/proofs/Erdos191.erdos_191.variants.three_colours.lean (via LTS Wiki)
-- Source: https://arxiv.org/pdf/1112.1548#page=3 (Rödl's observation)

/-!
Rödl's three-colour construction, as discussed by Conlon, Fox and Sudakov
(arXiv:1112.1548, p. 3). The earlier Left to Solve proof by @Genbox uses
the doubly exponential blocks, a counting argument for the local colourings
and a geometric series for sets meeting each block at most once.

Here the local argument applies to a finite subset of any ambient vertex
type. Count sets of red edges in two intervals of the subset lattice, then
use each colouring directly on its block. Both global cases estimate the
same sum of geometric weights.
-/

open Finset

private lemma small_mono {A : Type*} [DecidableEq A] (S : Finset A) (L : ℕ)
    (bound : #S ≤ 2 ^ L) :
    ∃ R : Finset (Finset A), ∀ X ⊆ S, ∀ i : Fin 3,
      (∀ e ∈ X.powersetCard 2, (if e ∈ R then (1 : Fin 3) else 0) = i) → #X < 2 * L + 3 := by
  let k := 2 * L + 3
  let E := S.powersetCard 2
  let bad (Y : Finset A) := Icc (Y.powersetCard 2) E ∪ (E \ Y.powersetCard 2).powerset
  -- Clear the probability denominator on each k-set. This also covers #S < k.
  have fewer : #((S.powersetCard k).biUnion bad) < #(E.powerset) := by
    refine (Nat.mul_lt_mul_right (show 0 < (2 : ℕ) ^ k.choose 2 by positivity)).1 ?_
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ card_biUnion_le) ?_
    rw [sum_mul]
    calc
      _ ≤ #(S.powersetCard k) * (2 * 2 ^ #E) := sum_le_card_nsmul _ _ _ fun Y hY => by
        obtain ⟨hs, hc⟩ := mem_powersetCard.1 hY
        have sub : Y.powersetCard 2 ⊆ E := powersetCard_mono hs
        refine (Nat.mul_le_mul_right _ (card_union_le ..)).trans ?_
        rw [card_Icc_finset sub, card_powerset, card_sdiff_of_subset sub, ← two_mul,
          mul_assoc, ← pow_add, ← hc, ← card_powersetCard, Nat.sub_add_cancel (card_le_card sub)]
      _ < _ := by
        rw [card_powersetCard, card_powerset, ← mul_assoc, mul_comm (2 ^ #E)]
        refine Nat.mul_lt_mul_of_pos_right ?_ (by positivity)
        refine lt_of_le_of_lt (Nat.mul_le_mul_right 2
          ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left bound _))) ?_
        rw [← pow_mul, ← pow_succ]
        refine Nat.pow_lt_pow_right (by decide) ?_
        have h : k.choose 2 = k * (L + 1) := by
          rw [Nat.choose_two_right, show k - 1 = (L + 1) * 2 by dsimp [k]; omega,
            ← Nat.mul_assoc]
          simp
        rw [h]
        dsimp [k]
        nlinarith
  obtain ⟨R, hr, good⟩ := exists_mem_notMem_of_card_lt_card fewer
  have sub := mem_powerset.1 hr
  refine ⟨R, fun X hx i hi => ?_⟩
  by_contra! h
  obtain ⟨Y, hy, hk⟩ := exists_subset_card_eq h
  refine good (mem_biUnion.2 ⟨Y, mem_powersetCard.2 ⟨hy.trans hx, hk⟩, ?_⟩)
  by_cases b : i = 1
  · refine mem_union.2 (.inl (mem_Icc.2 ⟨fun e he => ?_, sub⟩))
    exact (Ne.ite_eq_left_iff (by decide : (1 : Fin 3) ≠ 0)).1
      ((hi e (powersetCard_mono hy he)).trans b)
  · refine mem_union.2 (.inr (mem_powerset.2 fun e he =>
      mem_sdiff.2 ⟨sub he, fun h => b ?_⟩))
    simpa [he] using (hi e (powersetCard_mono hy h)).symm

theorem OMA.solution : type_of% @Erdos191.erdos_191.variants.three_colours := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 / Real.log 2, fun n => ?_⟩
  let A := ↥(Icc 2 n)
  let j (x : A) := Nat.log 2 (Nat.log 2 (x : ℕ))
  have hbounds (x : A) : 2 ^ 2 ^ j x ≤ (x : ℕ) ∧ (x : ℕ) < 2 ^ 2 ^ (j x + 1) := by
    have hx2 : 2 ≤ (x : ℕ) := (mem_Icc.1 x.2).1
    have hl : 0 < Nat.log 2 (x : ℕ) := Nat.log_pos (by decide) hx2
    exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 hl.ne')).trans
        (Nat.pow_log_le_self 2 (by omega)),
      (Nat.lt_pow_succ_log_self (by decide) _).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)))⟩
  let block (b : ℕ) := univ.filter fun x : A => j x = b
  have loc (b : ℕ) := small_mono (block b) (2 ^ (b + 1)) (by
    refine (card_le_card_of_injOn (t := range (2 ^ 2 ^ (b + 1))) Subtype.val
      (fun x hx => mem_range.2 ?_) Subtype.val_injective.injOn).trans_eq (card_range _)
    exact (mem_filter.1 hx).2 ▸ (hbounds x).2)
  choose red good using loc
  let col (x y : A) : Fin 3 :=
    if j x = j y then if {x, y} ∈ red (j x) then 1 else 0 else 2
  have sym (x y : A) : col x y = col y x := by
    by_cases h : j x = j y
    · unfold col; rw [if_pos h, if_pos h.symm, h, pair_comm]
    · simp [col, h, Ne.symm h]
  refine ⟨Sym2.lift ⟨col, sym⟩, fun X ⟨i, hi⟩ => ?_⟩
  have weight (x : A) : 1 / Real.log ((x : ℕ) : ℝ) ≤ (1/2 : ℝ) ^ j x / Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ 2 ^ j x : ℕ))
      (by exact_mod_cast (hbounds x).1 : ((2 ^ 2 ^ j x : ℕ) : ℝ) ≤ (x : ℝ))
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    rw [div_pow, one_pow, div_div]
    exact one_div_le_one_div_of_le (by positivity) h
  refine lt_of_le_of_lt (sum_le_sum fun x (_ : x ∈ X) => weight x) ?_
  rw [← sum_div]
  refine div_lt_div_of_pos_right ?_ hlog
  by_cases hc : i = 2
  · subst i
    have inj : Set.InjOn j (X : Set A) := fun x hx y hy h => by
      by_contra hn
      have ne : col x y ≠ 2 := by unfold col; rw [if_pos h]; split <;> decide
      exact ne (hi x hx y hy hn)
    have ha : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have h := (summable_geometric_of_norm_lt_one ha).sum_le_tsum (X.image j)
      fun _ _ => by positivity
    rw [sum_image inj, tsum_geometric_of_norm_lt_one ha] at h
    linarith
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · norm_num
    let b := j x₀
    have same (x : A) (hx : x ∈ X) : j x = b := by
      by_cases h : x = x₀
      · simp [b, h]
      by_contra hne
      exact hc ((hi x hx x₀ hx₀ h).symm.trans (by simp [col, show j x ≠ j x₀ from hne]))
    have hcard := good b X (fun x hx => mem_filter.2 ⟨mem_univ _, same x hx⟩) i (by
      intro e he
      obtain ⟨hs, hsize⟩ := mem_powersetCard.1 he
      obtain ⟨x, y, h, rfl⟩ := card_eq_two.1 hsize
      have hx := hs (mem_insert_self x {y})
      have hy := hs (mem_insert_of_mem (mem_singleton_self y))
      have hm : col x y = i := hi x hx y hy h
      simpa [col, same x hx, same y hy] using hm)
    rw [pow_succ] at hcard
    calc
      _ = ∑ _x ∈ X, (1/2 : ℝ) ^ b := sum_congr rfl fun x hx => by rw [same x hx]
      _ < 8 := by
        rw [sum_const, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one]
        refine (div_lt_iff₀ (by positivity)).2 ?_
        have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast (show #X < 8 * 2 ^ b by omega)
