import OMAReductions.R_Erdos627_erdos_627_R1

namespace OMA.R_Erdos627_erdos_627_R1_H2_R1

/-- Ramsey product estimate. The upper estimate must survive restriction to
subsets above a cutoff whose singleton coloring costs at most one grid unit. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ p N : ℕ, ∀ n ≥ N, ∃ t : ℕ,
    r * (Nat.log 2 n)^2 * t ≤ n ∧
    (∀ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), t < U.card →
      ∃ A B : Finset (Fin n), A ⊆ U ∧ B ⊆ U ∧
        (∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) ∧
        (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
        r * (Nat.log 2 n)^2 ≤ (p + 1) * A.card * B.card) ∧
    (∃ (G : SimpleGraph (Fin n)) (w a : ℕ), 1 ≤ w ∧ 1 ≤ a ∧
      (∀ A : Finset (Fin n), (∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) → A.card ≤ w) ∧
      (∀ B : Finset (Fin n), (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) → B.card ≤ a) ∧
      p * w * a ≤ r * (Nat.log 2 n)^2)

/-- Finite greedy coloring lemma. Remove independent sets of size at least
D / b until at most t vertices remain, then give each its own color. -/
def H2 : Prop :=
  ∀ (n t D b : ℕ) (G : SimpleGraph (Fin n)), 0 < D →
    (∀ U : Finset (Fin n), t < U.card →
      ∃ B : Finset (Fin n), B ⊆ U ∧
        (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧ D ≤ b * B.card) →
    ∃ c : ℕ, (∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
      D * c ≤ b * n + D * t

theorem main : H1 → H2 → OMA.R_Erdos627_erdos_627_R1.H2 := by
  classical
  intro ramsey greedy k hk
  obtain ⟨p, N, h⟩ := ramsey (2*k) (by omega)
  refine ⟨p, 2*k, max 4 N, by omega, le_max_left _ _, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by omega
  obtain ⟨t, ht, upper, G, w, a, hw, ha, cl, ind, bound⟩ := h n (by omega)
  let L := (Nat.log 2 n)^2
  have hl : 0 < Nat.log 2 n := Nat.log_pos (by decide) (by omega)
  constructor
  · intro F
    let C := fun A : Finset (Fin n) => ∀ u ∈ A, ∀ v ∈ A, u ≠ v → F.Adj u v
    let S := Finset.univ.filter C
    have mem : ∀ A, A ∈ S ↔ C A := by simp [S]
    let x : Fin n := ⟨0, by omega⟩
    have hx : ({x} : Finset (Fin n)) ∈ S := (mem _).mpr (by simp [C])
    obtain ⟨A, hA, hm⟩ := S.exists_max_image Finset.card ⟨_, hx⟩
    have hA1 : 1 ≤ A.card := by simpa using hm _ hx
    obtain ⟨c, hc, cost⟩ := greedy n t (2*k*L) ((p+1)*A.card) F
      (by unfold L; positivity) (by
        intro U hU
        obtain ⟨T, B, _, hB, hT, hi, hb⟩ := upper F U hU
        exact ⟨B, hB, hi, hb.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (hm T ((mem T).mpr hT))))⟩)
    refine ⟨c, A.card, hA1, hc, ⟨A, rfl, (mem A).mp hA⟩, ?_⟩
    have extra : 2*k*L*t ≤ A.card*n := ht.trans (by simpa using Nat.mul_le_mul_right n hA1)
    calc
      _ = k * (2*k*L*c) := by unfold L; ring
      _ ≤ k * ((p+1)*A.card*n + A.card*n) :=
        Nat.mul_le_mul_left _ (cost.trans (Nat.add_le_add_left extra _))
      _ = _ := by ring
  · let c := (n-1)/a + 1
    have small : (c-1)*a ≤ n-1 := by simpa [c] using Nat.div_mul_le_self (n-1) a
    have big : n ≤ c*a := by
      have hmod := Nat.mod_lt (n-1) ha
      have eq := Nat.mod_add_div (n-1) a
      unfold c
      rw [Nat.add_mul, one_mul, Nat.mul_comm ((n-1)/a)]
      omega
    refine ⟨G, c, w, Nat.succ_pos _, hw, ?_, ?_, ?_⟩
    · intro f
      obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) (n := a)
        (by simp only [Fintype.card_fin]; omega)
      by_contra! bad
      apply (not_lt_of_ge (ind _ ?_)) hy
      intro u hu v hv huv
      exact bad u v huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    · intro s hs
      by_contra! bad
      have := cl s bad
      omega
    · calc
        _ ≤ p*w*(c*a) := Nat.mul_le_mul_left _ big
        _ = p*w*a*c := by ring
        _ ≤ 2*k*(Nat.log 2 n)^2*c := Nat.mul_le_mul_right _ bound
        _ = _ := by ring

end OMA.R_Erdos627_erdos_627_R1_H2_R1
