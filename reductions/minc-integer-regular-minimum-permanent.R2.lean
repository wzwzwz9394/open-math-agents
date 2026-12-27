import OMAStatements.S_minc_integer_regular_minimum_permanent

/- Credit: @bigdegenenergy -/

namespace OMA.R_minc_integer_regular_minimum_permanent_R2

open S_minc_integer_regular_minimum_permanent (IsLineRegular IsZeroOne)
open scoped BigOperators

/-- The sharp line-sum-two bound, with a binary minimizer. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ B : Matrix (Fin n) (Fin n) ℕ,
      IsLineRegular n 2 B ∧ IsZeroOne n B ∧ Matrix.permanent B = 2) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n 2 A → 2 ≤ Matrix.permanent A)

/-- The remaining line sums. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n k A →
      ∃ B : Matrix (Fin n) (Fin n) ℕ,
        IsLineRegular n k B ∧ IsZeroOne n B ∧ Matrix.permanent B ≤ Matrix.permanent A

lemma support_matching {n k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsLineRegular n k A) :
    ∃ p : Equiv.Perm (Fin n), ∀ j, 0 < A (p j) j := by
  classical
  let t (j : Fin n) := Finset.univ.filter (fun i => 0 < A i j)
  -- A set of columns sends all its mass into its neighboring rows, each of capacity k.
  have hall (s : Finset (Fin n)) : s.card ≤ (s.biUnion t).card := by
    have hs (j : Fin n) (hj : j ∈ s) : ∑ i ∈ s.biUnion t, A i j = k := by
      rw [← hA.2 j]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_contra hne
      apply hi
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩⟩
    have hmass : s.card * k ≤ (s.biUnion t).card * k := calc
      s.card * k = ∑ j ∈ s, ∑ i ∈ s.biUnion t, A i j := by
        rw [Finset.sum_congr rfl hs]; simp
      _ = ∑ i ∈ s.biUnion t, ∑ j ∈ s, A i j := Finset.sum_comm
      _ ≤ ∑ _i ∈ s.biUnion t, k := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hA.1 i]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right hmass hk
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩,
    fun j => (Finset.mem_filter.mp (hm j)).2⟩

private lemma sum_column_indicator {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) :
    (∑ i : Fin n, if i = p j then (1 : ℕ) else 0) = 1 := by simp

private lemma sum_row_indicator {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ j : Fin n, if i = p j then (1 : ℕ) else 0) = 1 := by
  simp only [← p.symm_apply_eq]; simp

private lemma permanent_lower_two {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsLineRegular n 2 A) :
    2 ≤ Matrix.permanent A := by
  classical
  obtain ⟨p, hp⟩ := support_matching (by decide : 0 < 2) hA
  let C : Matrix (Fin n) (Fin n) ℕ := fun i j => A i j - (if i = p j then 1 else 0)
  have hadd (i j : Fin n) : C i j + (if i = p j then 1 else 0) = A i j := by
    by_cases e : i = p j
    · subst i
      simpa [C] using Nat.sub_add_cancel (hp j)
    · simp [C, e]
  have hC : IsLineRegular n 1 C := by
    constructor
    · intro i
      have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hadd i j)
      rw [Finset.sum_add_distrib, sum_row_indicator, hA.1 i] at h
      omega
    · intro j
      have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hadd i j)
      rw [Finset.sum_add_distrib, sum_column_indicator, hA.2 j] at h
      omega
  -- The residual matrix has line sum one, so its support matching uses its entire mass.
  obtain ⟨q, hq⟩ := support_matching (by decide : 0 < 1) hC
  let w (r : Equiv.Perm (Fin n)) := ∏ j, A (r j) j
  change 2 ≤ ∑ r, w r
  by_cases e : p = q
  · subst q
    have htwo (j : Fin n) : A (p j) j = 2 := by
      have he : C (p j) j + 1 = A (p j) j := by simpa only [if_true, eq_self] using hadd (p j) j
      have hl : 2 ≤ A (p j) j := (Nat.succ_le_succ (hq j)).trans_eq he
      have hu : A (p j) j ≤ ∑ i, A i j :=
        Finset.single_le_sum (f := fun i => A i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p j))
      rw [hA.2 j] at hu
      exact Nat.le_antisymm hu hl
    calc
      2 = (2 : ℕ) ^ 1 := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      _ = w p := by simp [w, htwo]
      _ ≤ ∑ r, w r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  · have hw (r : Equiv.Perm (Fin n)) (hr : ∀ j, 0 < A (r j) j) : 1 ≤ w r := by
      exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => (hr j).ne'))
    have hq' (j : Fin n) : 0 < A (q j) j := by
      rw [← hadd (q j) j]
      exact Nat.lt_of_lt_of_le (hq j) (Nat.le_add_right ..)
    calc
      2 ≤ w p + w q := Nat.add_le_add (hw p hp) (hw q hq')
      _ = ∑ r ∈ ({p, q} : Finset _), w r := by simp [e]
      _ ≤ ∑ r, w r := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma cyclic_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ B : Matrix (Fin n) (Fin n) ℕ,
      IsLineRegular n 2 B ∧ IsZeroOne n B ∧ Matrix.permanent B = 2 := by
  classical
  let r := finRotate n
  have hne (j : Fin n) : r j ≠ j := by
    apply Equiv.Perm.mem_support.mp
    change j ∈ (finRotate n).support
    rw [support_finRotate_of_le hn]
    exact Finset.mem_univ _
  let B : Matrix (Fin n) (Fin n) ℕ := fun i j =>
    (if i = j then 1 else 0) + (if i = r j then 1 else 0)
  have hB (i j : Fin n) : B i j = if i = j ∨ i = r j then 1 else 0 := by
    by_cases hij : i = j
    · subst i; simp [B, (hne j).symm]
    · by_cases hr : i = r j <;> simp [B, hij, hr, hne j]
  refine ⟨B, ?_, ?_, ?_⟩
  · constructor
    · intro i
      change (∑ j, ((if i = j then (1 : ℕ) else 0) + (if i = r j then 1 else 0))) = 2
      rw [Finset.sum_add_distrib, sum_row_indicator]
      simp
    · intro j
      change (∑ i, ((if i = j then (1 : ℕ) else 0) + (if i = r j then 1 else 0))) = 2
      rw [Finset.sum_add_distrib, sum_column_indicator]
      simp
  · intro i j
    rw [hB]
    split <;> simp
  · let w (p : Equiv.Perm (Fin n)) := ∏ j, B (p j) j
    let idp := Equiv.refl (Fin n)
    have hd : idp ≠ r := by
      intro h
      let j : Fin n := ⟨0, by omega⟩
      exact hne j (congrArg (fun p : Equiv.Perm (Fin n) => p j) h.symm)
    have wid : w idp = 1 := by simp [w, hB, idp]
    have wr : w r = 1 := by simp [w, hB]
    have only_two (p : Equiv.Perm (Fin n)) (hp : ∀ j, p j = j ∨ p j = r j) :
        p = idp ∨ p = r := by
      by_cases hall : ∀ j, p j = j
      · exact Or.inl (Equiv.ext hall)
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        -- Choosing the shift in one column forces the shift in the next by injectivity.
        have step (x : Fin n) (hx : p x = r x) : p (r x) = r (r x) := by
          rcases hp (r x) with he | he
          · exact (hne x (p.injective (he.trans hx.symm))).elim
          · exact he
        have orbit (m : ℕ) : p ((r ^ m) j) = r ((r ^ m) j) := by
          induction m with
          | zero => simpa using (hp j).resolve_left hj
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact step _ ih
        right
        apply Equiv.ext
        intro x
        obtain ⟨m, hm⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq (hne j) (hne x)
        rw [← hm]
        exact orbit m
    change (∑ p, w p) = 2
    calc
      (∑ p, w p) = ∑ p ∈ ({idp, r} : Finset _), w p := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp
        by_contra hw
        apply hp
        have hz (j : Fin n) : B (p j) j ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ _)
        have hs (j : Fin n) : p j = j ∨ p j = r j := by
          by_contra h
          exact hz j (by simp [hB, h])
        simpa using only_two p hs
      _ = 2 := by simp [hd, wid, wr]

/-- Hall's theorem and the cyclic witness settle the entire line-sum-two case. -/
theorem line_sum_two : H1 := by
  intro n hn
  exact ⟨cyclic_witness n hn, fun _ hA => permanent_lower_two hn hA⟩

theorem main : H1 → H2 → type_of% @OMA.S_minc_integer_regular_minimum_permanent.main := by
  intro h1 h2 n k hk hkn A hA
  by_cases hk1 : k = 1
  · subst k
    refine ⟨A, hA, ?_, le_rfl⟩
    intro i j
    have h : A i j ≤ ∑ l, A i l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hA.1 i] at h
    omega
  by_cases hk2 : k = 2
  · subst k
    obtain ⟨⟨B, hB, h01, hper⟩, hlower⟩ := h1 n hkn
    exact ⟨B, hB, h01, hper.le.trans (hlower A hA)⟩
  exact h2 n k (by omega) hkn A hA

end OMA.R_minc_integer_regular_minimum_permanent_R2
