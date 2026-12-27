import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Compare a finite rank with its exponent-p completion. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter FreeGroup

private theorem pow_norm_le (A : FreeGroup (Fin 2)) (p : ℕ) : (A ^ p).norm ≤ p * A.norm := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right ih _)

/-- Short words survive passage from a finite prefix to its exponent-p completion.
The earlier special relations are fixed. No choices of new periods enter the completion. -/
def H1 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    let F := FreeGroup (Fin 2)
    let dc (K : Subgroup F) (A x y : F) :=
      ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K
    let per (K : Subgroup F) (i : ℕ) (A : F) :=
      A.norm = i ∧
        (∀ B : F, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B : F, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord
    let special (K : Subgroup F) (i : ℕ) : Set F :=
      {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}
    let short (i : ℕ) : Set F := {w | ∃ A, A.norm ≤ i ∧ w = A ^ p}
    let history (J : Set ℕ) : ℕ → Set F :=
      Nat.rec ∅ (fun i S =>
        S ∪ {w | i + 1 ∈ J ∧ w ∈ special (Subgroup.normalClosure (short i ∪ S)) (i + 1)})
    ∀ (J : Finset ℕ) (m : ℕ), (∀ i ∈ J, i ≤ m) → 0 < m →
      let S := history (J : Set ℕ) m
      ∀ x ∈ Subgroup.normalClosure (Set.range (fun A : F => A ^ p) ∪ S),
        ((∃ i ∈ J, 0 < i) ∨ p ≤ x.norm) →
          2 * x.norm < p * (m + 1) → x ∈ Subgroup.normalClosure (short m ∪ S)

/-- Each finite rank has a presentation using its earlier special relations and
all powers of words of bounded length. The special-relation rule is arbitrary. -/
def H2 : Prop :=
  ∀ (p : ℕ),
    let F := FreeGroup (Fin 2)
    ∀ (per : Subgroup F → ℕ → F → Prop)
      (special : Subgroup F → ℕ → Set F) (rel : Set ℕ → ℕ → Subgroup F),
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B : F, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B : F, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
      (∀ J, rel J 0 = ⊥) →
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure
        ((rel J i : Set F) ∪ {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
          {w | i + 1 ∈ J ∧ w ∈ special (rel J i) (i + 1)})) →
      let short (i : ℕ) : Set F := {w | ∃ A, A.norm ≤ i ∧ w = A ^ p}
      let history (J : Set ℕ) : ℕ → Set F :=
        Nat.rec ∅ (fun i S =>
          S ∪ {w | i + 1 ∈ J ∧ w ∈ special (Subgroup.normalClosure (short i ∪ S)) (i + 1)})
      ∀ (J : Set ℕ) (i : ℕ),
        rel J i = Subgroup.normalClosure (short i ∪ history J i)

/-- A nontrivial free word of length below p survives the exponent-p quotient. -/
def H3 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ x : FreeGroup (Fin 2),
    x ∈ Subgroup.normalClosure (Set.range (fun A : FreeGroup (Fin 2) => A ^ p)) →
      x.norm < p → x = 1

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro gap hPresentation short_survives
  filter_upwards [gap, eventually_ge_atTop 2] with h gap hh
  filter_upwards [gap] with d gap
  filter_upwards [gap] with n gap
  filter_upwards [gap] with p gap
  intro hp F dc per powers special J K hzero hstep m hm hmJ x hx
  let short (i : ℕ) : Set F := {w | ∃ A, A.norm ≤ i ∧ w = A ^ p}
  let history (J : Set ℕ) : ℕ → Set F :=
    Nat.rec ∅ (fun i S =>
      S ∪ {w | i + 1 ∈ J ∧ w ∈ special (Subgroup.normalClosure (short i ∪ S)) (i + 1)})
  let rel (J : Set ℕ) : ℕ → Subgroup F :=
    Nat.rec ⊥ (fun i K => Subgroup.normalClosure
      ((K : Set F) ∪ powers K (i + 1) ∪ {w | i + 1 ∈ J ∧ w ∈ special K (i + 1)}))
  change x ∈ Subgroup.normalClosure ((K m : Set F) ∪
    {w | w ∈ powers (K m) (m + 1) ∧ w.norm ≤ h * x.norm})
  rw [hstep] at hx
  have hn : x ∈ Subgroup.normalClosure ((K m : Set F) ∪ powers (K m) (m + 1)) := by
    refine Subgroup.normalClosure_mono (fun w hw => ?_) hx
    rcases hw with hw | ⟨hj, _⟩
    · exact hw
    · exact (hmJ hj).elim
  by_cases hlen : p * (m + 1) ≤ h * x.norm
  · refine Subgroup.normalClosure_mono (fun w hw => ?_) hn
    rcases hw with hw | ⟨A, hA, rfl⟩
    · exact Or.inl hw
    · apply Or.inr
      refine ⟨⟨A, hA, rfl⟩, (pow_norm_le A p).trans ?_⟩
      rwa [hA.1]
  · have hcanonical (i : ℕ) : K i = rel J i := by
      induction i with
      | zero => exact hzero
      | succ i ih => rw [hstep, ih]
    have hk := (hcanonical m).trans (hPresentation p per special rel (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl) J m)
    let S := history J m
    let L := Subgroup.normalClosure (Set.range (fun A : F => A ^ p) ∪ S)
    have old_le : K m ≤ L := by
      rw [hk]
      exact Subgroup.normalClosure_mono (fun w hw => by
        rcases hw with ⟨A, _, rfl⟩ | hw
        · exact Or.inl ⟨A, rfl⟩
        · exact Or.inr hw)
    have hxL : x ∈ L := by
      have hL : L.Normal := Subgroup.normalClosure_normal
      refine @Subgroup.normalClosure_le_normal _ _ _ L hL (fun w hw => ?_) x hn
      rcases hw with hw | ⟨A, _, rfl⟩
      · exact old_le hw
      · exact Subgroup.subset_normalClosure (Or.inl ⟨A, rfl⟩)
    have hshort : 2 * x.norm < p * (m + 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) (Nat.lt_of_not_ge hlen)
    apply Subgroup.subset_normalClosure
    apply Or.inl
    rw [hk]
    let I := (Finset.range (m + 1)).filter (fun i => i ∈ J)
    have hI (i : ℕ) (hi : i ≤ m) : i ∈ I ↔ i ∈ J := by
      simp [I, Nat.lt_succ_of_le hi]
    have histories (i : ℕ) (hi : i ≤ m) : history (I : Set ℕ) i = history J i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change history (I : Set ℕ) i ∪ {w | i + 1 ∈ I ∧ w ∈ special
          (Subgroup.normalClosure (short i ∪ history (I : Set ℕ) i)) (i + 1)} =
          history J i ∪ {w | i + 1 ∈ J ∧ w ∈ special
            (Subgroup.normalClosure (short i ∪ history J i)) (i + 1)}
        rw [ih (by omega), hI (i + 1) hi]
    have hi (i : ℕ) (hi : i ∈ I) : i ≤ m :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hSame := histories m le_rfl
    change x ∈ Subgroup.normalClosure (Set.range (fun A : F => A ^ p) ∪ history J m) at hxL
    rw [← hSame] at hxL
    by_cases needsCompletionBound : (∃ i ∈ I, 0 < i) ∨ p ≤ x.norm
    · have hresult := gap hp I m hi hm x hxL needsCompletionBound hshort
      change x ∈ Subgroup.normalClosure (short m ∪ history (I : Set ℕ) m) at hresult
      rwa [hSame] at hresult
    · have hI0 (i : ℕ) : i + 1 ∉ I := fun h =>
        needsCompletionBound (Or.inl ⟨i + 1, h, Nat.succ_pos i⟩)
      have hEmpty (i : ℕ) : history (I : Set ℕ) i = ∅ := by
        induction i with
        | zero => rfl
        | succ i ih =>
          change history (I : Set ℕ) i ∪ {w | i + 1 ∈ I ∧ w ∈ special
            (Subgroup.normalClosure (short i ∪ history (I : Set ℕ) i)) (i + 1)} = ∅
          simp [ih, hI0 i]
      rw [hEmpty m, Set.union_empty] at hxL
      have hn : x.norm < p := lt_of_not_ge (fun h => needsCompletionBound (Or.inr h))
      rw [short_survives p hp x hxL hn]
      exact Subgroup.one_mem _

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
