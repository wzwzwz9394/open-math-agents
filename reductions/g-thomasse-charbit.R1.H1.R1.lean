import OMAReductions.R_g_thomasse_charbit_R1

-- Reduction g-thomasse-charbit.R1.H1.R1 of step g-thomasse-charbit.R1.H1
-- Credit: @qixingyiguan

/-!
Thin the digraph before looking for an obstruction. The first problem asks for a
five-step bound with no voting assumption. The second only concerns girth five.
It asks for an integral weighting of edges (given by repetitions) forcing at
least one quarter of the weight backwards in every order. There is no voter
profile or bound on its size in either problem.
-/

namespace OMA.R_g_thomasse_charbit_R1_H1_R1

open Finset

/-- A short closed walk in a graph of uniform indegree. D v lists predecessors of v. -/
def H1 : Prop :=
  ∀ (N : ℕ), 7 < N → ∀ D : Fin N → Finset (Fin N),
    (∀ v, (D v).card = (N + 3) / 4) →
    ∃ (L : ℕ) (hL : 0 < L), L ≤ 5 ∧ ∃ c : Fin L → Fin N,
      ∀ j : Fin L, c j ∈ D (c ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩)

/-- An order-independent feedback certificate for the remaining induced pentagon case. -/
def H2 : Prop :=
  ∀ (N : ℕ), 7 < N → ∀ D : Fin N → Finset (Fin N),
    (∀ v, (D v).card = (N + 3) / 4) →
    (∀ (L : ℕ) (hL : 0 < L), L < 5 → ¬ ∃ c : Fin L → Fin N,
      ∀ j : Fin L, c j ∈ D (c ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩)) →
    ∀ c : Fin 5 → Fin N, Function.Injective c →
    (∀ a b : Fin 5, c a ∈ D (c b) ↔ b.val = (a.val + 1) % 5) →
    ∃ (m : ℕ) (x y : Fin m → Fin N), 0 < m ∧ (∀ j, x j ∈ D (y j)) ∧
      ∀ p : Fin N ≃ Fin N, 4 * (univ.filter fun j => p (x j) < p (y j)).card ≤ 3 * m

/-- A strict column threshold survives averaging in at least one row. -/
lemma certificate_obstruction {k m : ℕ} (hm : 0 < m)
    (P : Fin m → Fin k → Prop) [∀ j i, Decidable (P j i)]
    (h : ∀ j, 3 * k < 4 * (univ.filter (P j)).card) :
    ∃ i, 3 * m < 4 * (univ.filter fun j => P j i).card := by
  by_contra! hn
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  have he : (∑ j, (univ.filter (P j)).card) =
      ∑ i, (univ.filter fun j => P j i).card := by
    simp only [card_filter]
    exact sum_comm
  have lo : ∑ _j : Fin m, 3 * k < ∑ j, 4 * (univ.filter (P j)).card :=
    sum_lt_sum_of_nonempty hne fun j _ => h j
  have hi : (∑ i, 4 * (univ.filter fun j => P j i).card) ≤ ∑ _i : Fin k, 3 * m :=
    sum_le_sum fun i _ => hn i
  rw [← mul_sum _ _ 4, he, mul_sum] at lo
  have bad := lo.trans_le hi
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at bad
  exact (ne_of_lt bad) (by ring)

theorem main : H1 → H2 → OMA.R_g_thomasse_charbit_R1.H1 := by
  intro short cert N k hN hk r
  by_contra! h
  let A (v : Fin N) := univ.filter fun u : Fin N =>
    3 * k < 4 * (univ.filter fun i : Fin k => r i u < r i v).card
  have size (v : Fin N) : (N + 3) / 4 ≤ (A v).card := by
    have h' : N ≤ 4 * (A v).card := h v
    omega
  choose D sub card using fun v => exists_subset_card_eq (size v)
  have votes (u v : Fin N) (e : u ∈ D v) :
      3 * k < 4 * (univ.filter fun i : Fin k => r i u < r i v).card :=
    (mem_filter.mp (sub v e)).2
  have girth : ∀ (L : ℕ) (hL : 0 < L), L < 5 → ¬ ∃ c : Fin L → Fin N,
      ∀ j : Fin L, c j ∈ D (c ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩) := by
    rintro L hL hlt ⟨c, hc⟩
    let r' := fun i => (r i).trans (finCongr (Fintype.card_fin N).symm)
    have edge (u v : Fin N) (e : u ∈ D v) :
        (3 / 4 : ℝ) * k < ((univ.filter fun i : Fin k => r' i u < r' i v).card : ℝ) := by
      have ev : (3 : ℝ) * k <
          4 * ((univ.filter fun i : Fin k => r i u < r i v).card : ℝ) := by
        exact_mod_cast votes u v e
      simp only [r', Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast] at ev ⊢
      linarith
    have gl := OMA.R_g_thomasse_charbit_R1.cycle_length_gt_inv_one_sub
      (by omega : 0 < k) r' (by norm_num : (3 / 4 : ℝ) < 1) hL c
      (fun j => edge _ _ (hc j))
    have bound : (L : ℝ) ≤ 4 := by exact_mod_cast (show L ≤ 4 by omega)
    norm_num at gl
    linarith
  obtain ⟨L, hL, hle, c, hc⟩ := short N hN D card
  have eq : L = 5 := le_antisymm hle (le_of_not_gt fun hl => girth L hL hl ⟨c, hc⟩)
  subst L
  obtain ⟨inj, chord⟩ := OMA.R_g_thomasse_charbit_R1.min_cycle_inj_and_chordless
    (fun u v => u ∈ D v) hL c hc girth
  have induced (a b : Fin 5) : c a ∈ D (c b) ↔ b.val = (a.val + 1) % 5 := by
    refine ⟨chord a b, fun e => ?_⟩
    have eb : b = ⟨(a.val + 1) % 5, Nat.mod_lt _ hL⟩ := Fin.ext e
    rw [eb]
    exact hc a
  obtain ⟨m, x, y, hm, e, cap⟩ := cert N hN D card girth c inj induced
  obtain ⟨i, hi⟩ := certificate_obstruction hm
    (fun j i => r i (x j) < r i (y j)) (fun j => votes _ _ (e j))
  exact (cap (r i)).not_gt hi

end OMA.R_g_thomasse_charbit_R1_H1_R1
