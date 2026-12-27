import OMAReductions.R_two_source_log_entropy_R1

/-
Proof of `OMA.R_two_source_log_entropy_R1.H1` (Chor-Goldreich 1988 flat-source reduction).

We first prove a 1-source extreme-point inequality: for any probability distribution `X` on a
finite type `α` satisfying `∀ x, X x ≤ 1 / K` (`K ≥ 1`), and any weight function `f : α → ℝ`,
there exist `K`-element subsets `A_max, A_min ⊆ α` such that
  `(∑ x ∈ A_min, f x) / K ≤ ∑ x, f x * X x ≤ (∑ x ∈ A_max, f x) / K`.
This is proved directly by picking `A_max` maximizing `∑ x ∈ A, f x` over `Finset.univ.powersetCard K`
and comparing `f x` against the threshold `t = min_{a ∈ A_max} f a`. Applying the 1-source upper
and lower bounds sequentially to `X` and `Y` reduces any pair of independent min-entropy sources
to `K × K` flat-source combinatorial rectangles.
-/

open OMA.S_two_source_log_entropy

private lemma one_source_le {α : Type} [Fintype α] [DecidableEq α]
    (K : ℕ) (hK : 1 ≤ K) (f : α → ℝ) (X : α → ℝ)
    (hX : IsLaw X) (hbX : ∀ x, X x ≤ 1 / (K : ℝ)) :
    ∃ A : Finset α, A.card = K ∧
      (∑ x : α, f x * X x) ≤ (∑ x ∈ A, f x) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hKcard : K ≤ Fintype.card α := by
    have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) / (K : ℝ) := by
      calc (1 : ℝ) = ∑ x : α, X x := hX.2.symm
        _ ≤ ∑ _x : α, (1 / (K : ℝ)) := Finset.sum_le_sum (fun x _ => hbX x)
        _ = (Fintype.card α : ℝ) / (K : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have h2 : (K : ℝ) ≤ (Fintype.card α : ℝ) := by
      rwa [le_div_iff₀ hKpos, one_mul] at h1
    exact_mod_cast h2
  have hne_pc : (Finset.univ.powersetCard K : Finset (Finset α)).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using hKcard
  obtain ⟨A, hA_mem, hA_max⟩ :=
    Finset.exists_max_image (Finset.univ.powersetCard K) (fun S => ∑ x ∈ S, f x) hne_pc
  have hA_card : A.card = K := (Finset.mem_powersetCard.mp hA_mem).2
  have hswap : ∀ a ∈ A, ∀ b ∉ A, f b ≤ f a := by
    intro a ha b hb
    let A' : Finset α := insert b (A.erase a)
    have hb_er : b ∉ A.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    have hA'_card : A'.card = K := by
      rw [Finset.card_insert_of_notMem hb_er, Finset.card_erase_of_mem ha, hA_card]
      omega
    have hA'_mem : A' ∈ (Finset.univ.powersetCard K : Finset (Finset α)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA'_card⟩
    have hle := hA_max A' hA'_mem
    have hsum' : (∑ x ∈ A', f x) = f b + ((∑ x ∈ A, f x) - f a) := by
      rw [Finset.sum_insert hb_er, Finset.sum_erase_eq_sub ha]
    linarith
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image A f hA_ne
  set t : ℝ := f a₀
  have hpoint : ∀ x : α,
      (f x - t) * X x ≤ if x ∈ A then (f x - t) * (1 / (K : ℝ)) else 0 := by
    intro x
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      exact mul_le_mul_of_nonneg_left (hbX x) (sub_nonneg.mpr (ha₀_min x hx))
    · rw [if_neg hx]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hswap a₀ ha₀_mem x hx)) (hX.1 x)
  have hsum_le : (∑ x : α, (f x - t) * X x) ≤ ∑ x ∈ A, (f x - t) * (1 / (K : ℝ)) := by
    calc (∑ x : α, (f x - t) * X x)
      _ ≤ ∑ x : α, (if x ∈ A then (f x - t) * (1 / (K : ℝ)) else 0) :=
          Finset.sum_le_sum (fun x _ => hpoint x)
      _ = ∑ x ∈ A, (f x - t) * (1 / (K : ℝ)) := by
          rw [← Finset.sum_filter]
          congr 1
          ext x; simp
  have hlhs : (∑ x : α, (f x - t) * X x) = (∑ x : α, f x * X x) - t := by
    have h1 : (∑ x : α, (f x - t) * X x) = (∑ x : α, f x * X x) - t * (∑ x : α, X x) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hX.2, mul_one]
  have hrhs : (∑ x ∈ A, (f x - t) * (1 / (K : ℝ))) = (∑ x ∈ A, f x) / (K : ℝ) - t := by
    have h1 : (∑ x ∈ A, (f x - t) * (1 / (K : ℝ))) =
        ((∑ x ∈ A, f x) - (A.card : ℝ) * t) * (1 / (K : ℝ)) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, hA_card]
    field_simp [hKne]
  refine ⟨A, hA_card, ?_⟩
  linarith

private lemma one_source_ge {α : Type} [Fintype α] [DecidableEq α]
    (K : ℕ) (hK : 1 ≤ K) (f : α → ℝ) (X : α → ℝ)
    (hX : IsLaw X) (hbX : ∀ x, X x ≤ 1 / (K : ℝ)) :
    ∃ A : Finset α, A.card = K ∧
      (∑ x ∈ A, f x) / (K : ℝ) ≤ ∑ x : α, f x * X x := by
  obtain ⟨A, hA_card, hle⟩ := one_source_le K hK (fun x => -f x) X hX hbX
  refine ⟨A, hA_card, ?_⟩
  simp only [neg_mul, Finset.sum_neg_distrib, neg_div] at hle
  linarith

theorem OMA.solution : OMA.R_two_source_log_entropy_R1.H1 := by
  intro C n E hn hrect X Y hX hY hbX hbY
  set K : ℕ := n * 2 ^ C
  have hK : 1 ≤ K := by
    have h2 : 1 ≤ 2 ^ C := Nat.one_le_pow C 2 (by norm_num)
    exact Nat.mul_pos (by omega) h2
  have hKcast : (K : ℝ) = (n : ℝ) * (2 : ℝ) ^ C := by
    simp [K]
  have hbX' : ∀ x, X x ≤ 1 / (K : ℝ) := by
    intro x; rw [hKcast]; exact hbX x
  have hbY' : ∀ y, Y y ≤ 1 / (K : ℝ) := by
    intro y; rw [hKcast]; exact hbY y
  let g : (Fin n → Bool) → ℝ := fun x => ∑ y, if E x y then Y y else 0
  have hrewrite : (∑ x, ∑ y, if E x y then X x * Y y else 0) = ∑ x, g x * X x := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  have hrewriteA : ∀ A : Finset (Fin n → Bool),
      (∑ x ∈ A, g x) / (K : ℝ) =
        ∑ y, ((∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) * Y y := by
    intro A
    dsimp only [g]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hmul : (∑ x ∈ A, if E x y then Y y else 0) =
        (∑ x ∈ A, if E x y then (1 : ℝ) else 0) * Y y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> ring
    rw [hmul, mul_div_right_comm]
  have hrewriteAB : ∀ A B : Finset (Fin n → Bool),
      (∑ y ∈ B, (∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) / (K : ℝ) =
        (∑ x ∈ A, ∑ y ∈ B, if E x y then (1 : ℝ) else 0) / (((n : ℝ) * 2 ^ C) ^ 2) := by
    intro A B
    rw [← Finset.sum_div, div_div, ← sq, ← hKcast, Finset.sum_comm]
  have hupper : (∑ x, ∑ y, if E x y then X x * Y y else 0) - 1 / 2 ≤ 1 / 100 := by
    obtain ⟨A, hA, hle1⟩ := one_source_le K hK g X hX hbX'
    obtain ⟨B, hB, hle2⟩ :=
      one_source_le K hK (fun y => (∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) Y hY hbY'
    have hcomb : (∑ x, ∑ y, if E x y then X x * Y y else 0) ≤
        (∑ x ∈ A, ∑ y ∈ B, if E x y then (1 : ℝ) else 0) / (((n : ℝ) * 2 ^ C) ^ 2) := by
      rw [hrewrite]
      calc (∑ x, g x * X x) ≤ (∑ x ∈ A, g x) / (K : ℝ) := hle1
        _ = ∑ y, ((∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) * Y y := hrewriteA A
        _ ≤ (∑ y ∈ B, (∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) / (K : ℝ) := hle2
        _ = (∑ x ∈ A, ∑ y ∈ B, if E x y then (1 : ℝ) else 0) / (((n : ℝ) * 2 ^ C) ^ 2) :=
            hrewriteAB A B
    have hAB := (abs_sub_le_iff.mp (hrect A B hA hB)).1
    linarith
  have hlower : -(1 / 100 : ℝ) ≤ (∑ x, ∑ y, if E x y then X x * Y y else 0) - 1 / 2 := by
    obtain ⟨A, hA, hge1⟩ := one_source_ge K hK g X hX hbX'
    obtain ⟨B, hB, hge2⟩ :=
      one_source_ge K hK (fun y => (∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) Y hY hbY'
    have hcomb : (∑ x ∈ A, ∑ y ∈ B, if E x y then (1 : ℝ) else 0) / (((n : ℝ) * 2 ^ C) ^ 2) ≤
        ∑ x, ∑ y, if E x y then X x * Y y else 0 := by
      rw [hrewrite]
      calc (∑ x ∈ A, ∑ y ∈ B, if E x y then (1 : ℝ) else 0) / (((n : ℝ) * 2 ^ C) ^ 2)
        _ = (∑ y ∈ B, (∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) / (K : ℝ) :=
            (hrewriteAB A B).symm
        _ ≤ ∑ y, ((∑ x ∈ A, if E x y then (1 : ℝ) else 0) / (K : ℝ)) * Y y := hge2
        _ = (∑ x ∈ A, g x) / (K : ℝ) := (hrewriteA A).symm
        _ ≤ ∑ x, g x * X x := hge1
    have hAB := (abs_sub_le_iff.mp (hrect A B hA hB)).2
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩
