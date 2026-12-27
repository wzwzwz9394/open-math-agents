import OMAReductions.R_Erdos563_erdos_563_R1

namespace OMA.R_Erdos563_erdos_563_R1_H2_R1

open scoped Classical

-- Coarse bounds from ordinary Ramsey theory and random graphs.
def H1 : Prop :=
  let Feasible := fun (α : ℝ) (n m : ℕ) =>
    ∃ G : SimpleGraph (Fin n), ∀ X : Finset (Fin n), m ≤ X.card →
        α * ((X.card * (X.card - 1) : ℕ) : ℝ) <
          (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ∧
        (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) <
          (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ)
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
    ∃ a b : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ m : ℕ, Feasible α n m → a * Real.log n ≤ m) ∧
      (∃ m : ℕ, Feasible α n m ∧ (m : ℝ) ≤ b * Real.log n)

-- Amplification with arbitrarily small loss per copy for large seeds.
def H2 : Prop :=
  let Feasible := fun (α : ℝ) (n m : ℕ) =>
    ∃ G : SimpleGraph (Fin n), ∀ X : Finset (Fin n), m ≤ X.card →
        α * ((X.card * (X.card - 1) : ℕ) : ℝ) <
          (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ∧
        (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) <
          (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ)
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
    ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ b m : ℕ, B ≤ b → Feasible α b m →
      ∀ k : ℕ, 0 < k → ∃ t : ℕ, Feasible α (b ^ k) t ∧
        (t : ℝ) ≤ k * ((m : ℝ) + δ * Real.log b)

-- Restrict a witness to an induced subgraph.
def H3 : Prop :=
  let Feasible := fun (α : ℝ) (n m : ℕ) =>
    ∃ G : SimpleGraph (Fin n), ∀ X : Finset (Fin n), m ≤ X.card →
        α * ((X.card * (X.card - 1) : ℕ) : ℝ) <
          (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ∧
        (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) <
          (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ)
  ∀ (α : ℝ) (n N m : ℕ), n ≤ N → Feasible α N m → Feasible α n m

theorem main : H1 → H2 → H3 → OMA.R_Erdos563_erdos_563_R1.H2 := by
  intro bounds amp restrict α ha hb
  let Feasible := fun (α : ℝ) (n m : ℕ) =>
    ∃ G : SimpleGraph (Fin n), ∀ X : Finset (Fin n), m ≤ X.card →
        α * ((X.card * (X.card - 1) : ℕ) : ℝ) <
          (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ∧
        (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) <
          (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ)
  let Lower := fun (α : ℝ) => {r : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, Feasible α n m → r * Real.log n ≤ m}
  obtain ⟨a, u, apos, N, hN⟩ := bounds α ha hb
  have mem : a ∈ Lower α := ⟨N, fun n hn => (hN n hn).1⟩
  have bd : BddAbove (Lower α) := by
    refine ⟨u, ?_⟩
    rintro r ⟨M, hM⟩
    let n := N + M + 2
    obtain ⟨m, hm, hu⟩ := (hN n (by dsimp [n]; omega)).2
    have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by dsimp [n]; omega))
    exact le_of_mul_le_mul_right ((hM n (by dsimp [n]; omega) m hm).trans hu) hp
  let c := sSup (Lower α)
  have hc : 0 < c := apos.trans_le (le_csSup bd mem)
  refine ⟨c, hc, ?_⟩
  intro ε he
  obtain ⟨r, ⟨M, hM⟩, hr⟩ := exists_lt_of_lt_csSup (show (Lower α).Nonempty from ⟨a, mem⟩)
    (show c - ε < sSup (Lower α) by change c - ε < c; linarith)
  obtain ⟨B, hB⟩ := amp α ha hb (ε / 4) (by positivity)
  have seed : c + ε / 4 ∉ Lower α := by
    intro h
    have : c + ε / 4 ≤ c := le_csSup bd h
    linarith
  unfold Lower at seed
  simp only [Set.mem_setOf_eq] at seed
  push Not at seed
  obtain ⟨b, hbB, m, hm, hsmall⟩ := seed (B + 2)
  have b1 : 1 < b := by omega
  have lb : 0 < Real.log b := Real.log_pos (by exact_mod_cast b1)
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp ((c + ε / 2) * Real.log b / (ε / 2)))
  refine ⟨M + L + 2, ?_⟩
  intro n hn
  have n1 : 1 < n := by omega
  have ln : 0 < Real.log n := Real.log_pos (by exact_mod_cast n1)
  constructor
  · have overhead : (c + ε / 2) * Real.log b < Real.log n * (ε / 2) := by
      apply (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr
        (hL.trans_le (by exact_mod_cast (show L ≤ n by omega)))
    let j := ⌊Real.log n / Real.log b⌋₊
    have hj : (j : ℝ) * Real.log b ≤ Real.log n :=
      (le_div_iff₀ lb).mp (Nat.floor_le (by positivity))
    have hnext : Real.log n < ((j : ℝ) + 1) * Real.log b :=
      (div_lt_iff₀ lb).mp (Nat.lt_floor_add_one _)
    have size : n ≤ b ^ (j + 1) := by
      have hh : Real.log n < Real.log ((b : ℝ) ^ (j + 1)) := by
        rw [Real.log_pow]
        push_cast
        exact hnext
      have hh' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh
      exact_mod_cast hh'.le
    obtain ⟨t, ht, cost⟩ := hB b m (by omega) hm (j + 1) (by omega)
    obtain ⟨G, hg⟩ := restrict α n _ t size ht
    refine ⟨t, G, cost.trans ?_, hg⟩
    push_cast
    calc
      _ ≤ ((j : ℝ) + 1) * ((c + ε / 2) * Real.log b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (c + ε / 2) * ((j : ℝ) * Real.log b) + (c + ε / 2) * Real.log b := by ring
      _ ≤ (c + ε / 2) * Real.log n + Real.log n * (ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hj (by positivity)) overhead.le
      _ = _ := by ring
  · intro m G hlt
    by_contra! h
    have hg : Feasible α n m := by
      refine ⟨G, ?_⟩
      intro X hx
      exact h X hx
    exact (not_le.mpr hlt) ((mul_le_mul_of_nonneg_right hr.le ln.le).trans
      (hM n (by omega) m hg))

end OMA.R_Erdos563_erdos_563_R1_H2_R1
