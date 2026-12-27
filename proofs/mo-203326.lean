import OMAStatements.S_mo_203326

open OMA.S_mo_203326

theorem OMA.solution : type_of% @OMA.S_mo_203326.main := by
  intro n hn
  classical
  let σ (k : ℕ) : BraidGroup n := if h : k < n - 1 then .of ⟨k, h⟩ else 1
  let D : ℕ → BraidGroup n := Nat.rec 1 fun k r => r * σ k
  have hcomm : ∀ {k l}, k + 1 < l ∨ l + 1 < k → σ k * σ l = σ l * σ k := fun {k l} h => by
    by_cases hk : k < n - 1
    · by_cases hl : l < n - 1
      · have h1 := PresentedGroup.one_of_mem (rels := artinRelators n)
          (Or.inl ⟨⟨k, hk⟩, ⟨l, hl⟩, by rw [lt_abs]; dsimp only; omega, rfl⟩)
        simp only [map_mul, map_inv, mul_inv_eq_one] at h1
        simp only [σ, dif_pos hk, dif_pos hl]; exact h1
      · simp [σ, hl]
    · simp [σ, hk]
  have hbraid : ∀ {k}, k + 1 < n - 1 →
      σ k * σ (k + 1) * σ k = σ (k + 1) * σ k * σ (k + 1) := fun {k} h => by
    have hk : k < n - 1 := by omega
    have h1 := PresentedGroup.one_of_mem (rels := artinRelators n)
      (Or.inr ⟨⟨k, hk⟩, ⟨k + 1, h⟩, rfl, rfl⟩)
    simp only [map_mul, map_inv, mul_inv_eq_one] at h1
    simp only [σ, dif_pos hk, dif_pos h]; exact h1
  have hDc : ∀ {i k}, k ≤ i → D k * σ (i + 1) = σ (i + 1) * D k := by
    intro i k
    induction k with
    | zero => intro _; simp [D]
    | succ k ih =>
      intro hk
      change D k * σ k * σ (i + 1) = σ (i + 1) * (D k * σ k)
      rw [mul_assoc, hcomm (Or.inl (by omega)), ← mul_assoc, ih (by omega), mul_assoc]
  have hDj : ∀ {i}, i + 1 < n - 1 → ∀ {k}, i + 2 ≤ k → D k * σ i = σ (i + 1) * D k := by
    intro i hi k hk
    induction k, hk using Nat.le_induction with
    | base =>
      change D i * σ i * σ (i + 1) * σ i = σ (i + 1) * (D i * σ i * σ (i + 1))
      rw [mul_assoc (D i), mul_assoc (D i), hbraid hi, ← mul_assoc, ← mul_assoc, hDc le_rfl,
        mul_assoc, mul_assoc]
    | succ k hk ih =>
      change D k * σ k * σ i = σ (i + 1) * (D k * σ k)
      rw [mul_assoc, hcomm (Or.inr (by omega)), ← mul_assoc, ih, mul_assoc]
  let S : Finset (BraidGroup n) := {σ 0, D (n - 1)}
  have hS : Subgroup.closure (S : Set (BraidGroup n)) = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    suffices h : σ i ∈ Subgroup.closure (S : Set (BraidGroup n)) by simpa [σ, hi] using h
    induction i with
    | zero => exact Subgroup.subset_closure (by simp [S])
    | succ i ih =>
      have hD : D (n - 1) ∈ Subgroup.closure (S : Set (BraidGroup n)) :=
        Subgroup.subset_closure (by simp [S])
      rw [eq_mul_inv_iff_mul_eq.mpr (hDj hi (k := n - 1) (by omega)).symm]
      exact mul_mem (mul_mem hD (ih (by omega))) (inv_mem hD)
  have : Group.FG (BraidGroup n) := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  refine ⟨this, le_antisymm ((Group.rank_le hS).trans Finset.card_le_two) ?_⟩
  obtain ⟨T, hT1, hT2⟩ := Group.rank_spec (BraidGroup n)
  rw [← hT1]
  by_contra hlt
  have hcommT : IsMulCommutative (Subgroup.closure (T : Set (BraidGroup n))) :=
    Subgroup.isMulCommutative_closure fun x hx y hy => by
      rw [Finset.card_le_one.mp (by omega) x hx y hy]
  have h01 : σ 0 * σ 1 = σ 1 * σ 0 :=
    setLike_mul_comm (s := Subgroup.closure (T : Set (BraidGroup n)))
      (hT2.symm ▸ trivial) (hT2.symm ▸ trivial)
  let φ : BraidGroup n →* Equiv.Perm ℕ :=
    PresentedGroup.toGroup (f := fun i : Fin (n - 1) => Equiv.swap (i : ℕ) (i + 1)) (by
      rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
        rcases lt_abs.mp hij with h | h <;>
          · ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> omega
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, hij]
        have h1 := Equiv.swap_mul_swap_mul_swap (x := (i : ℕ)) (y := i + 1) (z := i + 1 + 1)
          (by omega) (by omega)
        have h2 := Equiv.swap_mul_swap_mul_swap (x := (i : ℕ) + 1 + 1) (y := i + 1) (z := i)
          (by omega) (by omega)
        rw [Equiv.swap_comm ((i : ℕ) + 1) i, Equiv.swap_comm ((i : ℕ) + 1 + 1) (i + 1)] at h2
        rw [h2, h1, Equiv.swap_comm])
  have hφ : ∀ i : Fin (n - 1), φ (.of i) = Equiv.swap (i : ℕ) (i + 1) :=
    fun _ => PresentedGroup.toGroup.of _
  have e := congrArg (fun p : Equiv.Perm ℕ => p 0) (congrArg φ h01)
  simp only [σ, dif_pos (show 0 < n - 1 by omega), dif_pos (show 1 < n - 1 by omega),
    map_mul, hφ, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at e
  norm_num at e
