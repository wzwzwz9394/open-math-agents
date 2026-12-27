import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1

-- Credit: @S-Cassini-5895
-- Four high lines, following the endpoint method of @brownjasonlee and PR 373962.
-- Clamp all heights at 45. The two 47s and two further 46s have paid six
-- units above the cap, so we can forget the fourth point whenever the
-- chosen length-46 pair shares an endpoint with the length-47 pair.
-- Only newly introduced points incur charges. At the cutoff charge just
-- one endpoint for the greatest distance still missing.

namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1

open Finset

/-- Inward extension after reflection. -/
def H1 : Prop :=
  let gap := fun A : Finset (ZMod 144) =>
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A).sup id
  let step := fun (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) =>
    let k := gap A
    univ.inf' univ_nonempty fun x : ZMod 144 =>
      let B := insert x (insert (x + (k : ZMod 144)) A)
      (B \ A).card * k + f B
  308 ≤ step^[9] gap {0, 47, 46}

/-- Outward extension after reflection. -/
def H2 : Prop :=
  let gap := fun A : Finset (ZMod 144) =>
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A).sup id
  let step := fun (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) =>
    let k := gap A
    univ.inf' univ_nonempty fun x : ZMod 144 =>
      let B := insert x (insert (x + (k : ZMod 144)) A)
      (B \ A).card * k + f B
  308 ≤ step^[8] gap {0, 47, 93}

/-- Disjoint pairs. Reflection takes a start x to 1 - x. -/
def H3 : Prop :=
  let gap := fun A : Finset (ZMod 144) =>
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A).sup id
  let step := fun (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) =>
    let k := gap A
    univ.inf' univ_nonempty fun x : ZMod 144 =>
      let B := insert x (insert (x + (k : ZMod 144)) A)
      (B \ A).card * k + f B
  ∀ x : ZMod 144, x.val ≤ (1 - x).val →
    ({0, 47, x, x + 46} : Finset (ZMod 144)).card = 4 →
    263 ≤ step^[7] gap {0, 47, x, x + 46}

/-- A finite search gives a sound bound even if some distances remain missing. -/
lemma charge (M : ZMod 144 → ℕ)
    (cov : ∀ k ∈ Icc 1 45, ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k)) :
  let gap := fun A : Finset (ZMod 144) =>
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A).sup id
  let step := fun (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) =>
    let k := gap A
    univ.inf' univ_nonempty fun x : ZMod 144 =>
      let B := insert x (insert (x + (k : ZMod 144)) A)
      (B \ A).card * k + f B
  ∀ (n : ℕ) (A : Finset (ZMod 144)), step^[n] gap A + ∑ x ∈ A, M x ≤ ∑ x, M x := by
  intro gap step
  have witness (A : Finset (ZMod 144)) :
      ∃ x : ZMod 144, gap A ≤ M x ∧ gap A ≤ M (x + gap A) ∧
        (gap A = 0 ∨ x ∉ A ∨ x + (gap A : ZMod 144) ∉ A) := by
    let F := (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A
    change ∃ x : ZMod 144, F.sup id ≤ M x ∧ F.sup id ≤ M (x + (F.sup id : ℕ)) ∧
        (F.sup id = 0 ∨ x ∉ A ∨ x + ((F.sup id : ℕ) : ZMod 144) ∉ A)
    by_cases h : F.Nonempty
    · obtain ⟨k, hk, he⟩ := sup_mem_of_nonempty (f := id) h
      change k = F.sup id at he
      rw [← he]
      obtain ⟨hi, ho⟩ := mem_filter.mp hk
      obtain ⟨x, hx, hy⟩ := cov k hi
      refine ⟨x, hx, hy, Or.inr ?_⟩
      by_cases hx' : x ∈ A
      · exact Or.inr (ho x hx')
      · exact Or.inl hx'
    · rw [not_nonempty_iff_eq_empty.mp h, sup_empty]
      exact ⟨0, Nat.zero_le _, Nat.zero_le _, Or.inl rfl⟩
  intro n
  induction n with
  | zero =>
    intro A
    change gap A + ∑ x ∈ A, M x ≤ ∑ x, M x
    obtain ⟨x, hx, hy, ho⟩ := witness A
    have hs := sum_sdiff (f := M) (subset_univ A)
    have hl : gap A ≤ ∑ y ∈ univ \ A, M y := by
      rcases ho with h | h | h
      · exact h.le.trans (Nat.zero_le _)
      · exact hx.trans (single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
          (mem_sdiff.mpr ⟨mem_univ _, h⟩))
      · exact hy.trans (single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
          (mem_sdiff.mpr ⟨mem_univ _, h⟩))
    exact (Nat.add_le_add_right hl _).trans hs.le
  | succ n ih =>
    intro A
    obtain ⟨x, hx, hy, _⟩ := witness A
    let B := insert x (insert (x + (gap A : ZMod 144)) A)
    have hab : A ⊆ B := (subset_insert _ A).trans (subset_insert _ _)
    have pay : (B \ A).card * gap A ≤ ∑ y ∈ B \ A, M y := by
      have h : (∑ _y ∈ B \ A, gap A) ≤ ∑ y ∈ B \ A, M y := by
        apply sum_le_sum
        intro y h
        simp only [B, mem_sdiff, mem_insert] at h
        rcases h with ⟨rfl | rfl | ha, hn⟩
        · exact hx
        · exact hy
        · exact (hn ha).elim
      simpa only [sum_const, smul_eq_mul] using h
    have bound : step^[n+1] gap A ≤ (B \ A).card * gap A + step^[n] gap B := by
      rw [Function.iterate_succ_apply']
      exact inf'_le _ (mem_univ x)
    have hb := ih B
    have hdiff := sum_sdiff (f := M) hab
    omega

lemma capped_cost (M : ZMod 144 → ℕ) (h0 : M 0 = 47) (h47 : M 47 = 47)
    (hh : 4 ≤ (univ.filter fun x => 46 ≤ M x).card) :
    (∑ x, min 45 (M x)) + 6 ≤ ∑ x, M x := by
  let T : Finset (ZMod 144) := {0, 47}
  have ht : T.card = 2 := by decide
  have hs : (∑ x, (min 45 (M x) + (if 46 ≤ M x then 1 else 0) +
      (if x ∈ T then 1 else 0))) ≤ ∑ x, M x := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ T
    · have hx' : M x = 47 := by
        simp only [T, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0
        · exact h47
      simp [hx, hx']
    · simp only [if_neg hx]
      split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter] at hs
  have hT : (univ.filter fun x => x ∈ T) = T := by ext; simp
  rw [hT, ht] at hs
  omega

/-- Either a pair or its reflection has the smaller starting residue.
The two overlapping cases then start at 0 and 47. -/
lemma normalized (hi : H1) (ho : H2) (hd : H3)
    (M : ZMod 144 → ℕ) (h0 : M 0 = 45) (h47 : M 47 = 45)
    (cov : ∀ k ∈ Icc 1 45, ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k))
    (a : ZMod 144) (ha : a.val ≤ (1 - a).val) (h1 : M a = 45) (h2 : M (a + 46) = 45) :
    443 ≤ ∑ x, M x := by
  let gap := fun A : Finset (ZMod 144) =>
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A).sup id
  let step := fun (f : Finset (ZMod 144) → ℕ) (A : Finset (ZMod 144)) =>
    let k := gap A
    univ.inf' univ_nonempty fun x : ZMod 144 =>
      let B := insert x (insert (x + (k : ZMod 144)) A)
      (B \ A).card * k + f B
  have bound (A : Finset (ZMod 144)) (n c t : ℕ) (hc : A.card = c)
      (hA : ∀ u ∈ A, M u = 45) (ht : 443 ≤ t + c * 45) (hv : t ≤ step^[n] gap A) :
      443 ≤ ∑ x, M x := by
    have pay := charge M cov n A
    change step^[n] gap A + ∑ x ∈ A, M x ≤ ∑ x, M x at pay
    rw [sum_eq_card_nsmul hA, hc, smul_eq_mul] at pay
    exact (ht.trans (Nat.add_le_add_right hv _)).trans pay
  by_cases he : a = 0
  · subst a
    rw [zero_add] at h2
    exact bound {0,47,46} 9 3 308 (by decide) (by simp [h0,h47,h2]) (by decide) hi
  by_cases hf : a = 47
  · subst a
    rw [show (47 : ZMod 144) + 46 = 93 by decide] at h2
    exact bound {0,47,93} 8 3 308 (by decide) (by simp [h0,h47,h2]) (by decide) ho
  have hcard : ({0,47,a,a+46} : Finset (ZMod 144)).card = 4 := by
    have hr : ∀ x : ZMod 144, x.val ≤ (1 - x).val → x ≠ 0 → x ≠ 47 →
        ({0,47,x,x+46} : Finset (ZMod 144)).card = 4 := by decide +kernel
    exact hr a ha he hf
  exact bound {0,47,a,a+46} 7 4 263 hcard (by simp [h0,h47,h1,h2]) (by decide)
    (hd a ha hcard)

/-- The three finite bounds imply the slightly stronger 449. -/
lemma four_high (hi : H1) (ho : H2) (hd : H3)
    (M : ZMod 144 → ℕ) (h0 : M 0 = 47) (h47 : M 47 = 47)
    (hh : 4 ≤ (univ.filter fun x => 46 ≤ M x).card)
    (cov : ∀ k ∈ Icc 1 47, ∃ u : ZMod 144, k ≤ M u ∧ k ≤ M (u + k)) :
    449 ≤ ∑ x, M x := by
  let N := fun x => min 45 (M x)
  have hN0 : N 0 = 45 := by simp [N,h0]
  have hN47 : N 47 = 45 := by simp [N,h47]
  have hc (k : ℕ) (hk : k ∈ Icc 1 45) : ∃ u : ZMod 144, k ≤ N u ∧ k ≤ N (u + k) := by
    obtain ⟨l,r⟩ := mem_Icc.mp hk
    obtain ⟨u,hu,hv⟩ := cov k (mem_Icc.mpr ⟨l,by omega⟩)
    exact ⟨u, le_min r hu, le_min r hv⟩
  obtain ⟨a, ha, hb⟩ := cov 46 (by decide)
  norm_num at hb
  have ha' : N a = 45 := min_eq_left (by omega)
  have hb' : N (a+46) = 45 := min_eq_left (by omega)
  have hl : 443 ≤ ∑ x, N x := by
    by_cases h : a.val ≤ (1 - a).val
    · exact normalized hi ho hd N hN0 hN47 hc a h ha' hb'
    let R := fun x : ZMod 144 => N (47 - x)
    have hr (k : ℕ) (hk : k ∈ Icc 1 45) : ∃ u : ZMod 144, k ≤ R u ∧ k ≤ R (u + k) := by
      obtain ⟨u,hu,hv⟩ := hc k hk
      refine ⟨47 - (u+k), ?_, ?_⟩
      · simpa only [R, sub_sub_cancel] using hv
      · simpa only [R, show (47 : ZMod 144) - (47 - (u + k) + k) = u by ring] using hu
    have eq : (∑ x, R x) = ∑ x, N x := (Equiv.subLeft (47 : ZMod 144)).sum_comp N
    rw [← eq]
    apply normalized hi ho hd R (by simpa [R] using hN47) (by simpa [R] using hN0) hr (1-a)
    · rw [sub_sub_cancel]
      omega
    · rw [show R (1-a) = N (a+46) by exact congrArg N (show (47 : ZMod 144) - (1-a) = a + 46 by ring)]
      exact hb'
    · rw [show R (1-a+46) = N a by exact congrArg N (show (47 : ZMod 144) - (1-a+46) = a by ring)]
      exact ha'
  exact (Nat.add_le_add_right hl 6).trans (capped_cost M h0 h47 hh)

theorem main : H1 → H2 → H3 → OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1.H3 := by
  intro hi ho hd M h0 h47 _ hh _ _ cov
  exact (by decide : 448 ≤ 449).trans (four_high hi ho hd M h0 h47 hh cov)

end OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1
