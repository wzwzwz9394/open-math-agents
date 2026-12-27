import OMAReductions.R_e_erdos_girth_R1

-- Proof of step e-erdos-girth.R1.H1:
-- Explicit balanced complete bipartite graph on Fin n (vertices adjacent iff opposite parity),
-- proving extended girth ≥ 4 (every closed walk has even length) and edge count ≥ (n / 2)^2 ≥ n^2 / 9.

private def parityBip (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private lemma walk_parity {n : ℕ} {u v : Fin n} (w : (parityBip n).Walk u v) :
    (u.val + w.length) % 2 = v.val % 2 := by
  induction w with
  | nil =>
    simp
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    dsimp [parityBip] at hadj
    omega

private lemma four_le_egirth_parityBip (n : ℕ) : ((4 : ℕ) : ℕ∞) ≤ (parityBip n).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hpar : (a.val + w.length) % 2 = a.val % 2 := walk_parity w
  have h4 : 4 ≤ w.length := by omega
  exact ENat.natCast_le_natCast.mpr h4

private lemma edge_count_parityBip (n : ℕ) :
    (n / 2) * (n / 2) ≤ (parityBip n).edgeSet.ncard := by
  let φ : Fin (n / 2) × Fin (n / 2) → Sym2 (Fin n) := fun p =>
    s(⟨2 * p.1.val, by have := p.1.isLt; omega⟩, ⟨2 * p.2.val + 1, by have := p.2.isLt; omega⟩)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    dsimp [φ] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : i₁.val = i₂.val := by
        have := congrArg Fin.val h1
        dsimp at this
        omega
      have hj : j₁.val = j₂.val := by
        have := congrArg Fin.val h2
        dsimp at this
        omega
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    · have := congrArg Fin.val h1
      dsimp at this
      omega
  let E : Finset (Sym2 (Fin n)) := (Finset.univ : Finset (Fin (n / 2) × Fin (n / 2))).image φ
  have hE_sub : (E : Set (Sym2 (Fin n))) ⊆ (parityBip n).edgeSet := by
    intro e he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨⟨i, j⟩, _, rfl⟩
    rw [SimpleGraph.mem_edgeSet]
    change (2 * i.val) % 2 ≠ (2 * j.val + 1) % 2
    omega
  have hE_card : E.card = (n / 2) * (n / 2) := by
    dsimp [E]
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hle : (E : Set (Sym2 (Fin n))).ncard ≤ (parityBip n).edgeSet.ncard :=
    Set.ncard_le_ncard hE_sub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hE_card] at hle
  exact hle

theorem OMA.solution : OMA.R_e_erdos_girth_R1.H1 := by
  refine ⟨(1 : ℝ) / 9, by norm_num, 2, fun n hn => ?_⟩
  refine ⟨parityBip n, four_le_egirth_parityBip n, ?_⟩
  rw [Real.rpow_two]
  have hnat : (n / 2) * (n / 2) ≤ (parityBip n).edgeSet.ncard := edge_count_parityBip n
  have hreal : (((n / 2) * (n / 2) : ℕ) : ℝ) ≤ ((parityBip n).edgeSet.ncard : ℝ) :=
    Nat.cast_le.mpr hnat
  have hdiv : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have h : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast h
  have hmul : (((n / 2) * (n / 2) : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ) :=
    Nat.cast_mul (n / 2) (n / 2)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith
