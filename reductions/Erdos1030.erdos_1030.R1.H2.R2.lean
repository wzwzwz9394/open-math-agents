import OMAReductions.R_Erdos1030_erdos_1030_R1

/-!
Separate diagonal growth from the distribution of that growth between
the two single-coordinate increments. The first input follows from the
classical random colouring bound since 4/3 < √2. The other two inputs
are conjectural. Neither requires convergence of the off-diagonal ratio.
-/

namespace OMA.R_Erdos1030_erdos_1030_R1_H2_R2

open Filter SimpleGraph
open scoped Classical


/-- Exponential lower bound along a subsequence, with arbitrary prefactor. -/
def H1 : Prop :=
  ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ C * (4 / 3 : ℝ) ^ n < (classicalRamsey n n : ℝ)

/-- A late diagonal growth factor cannot subsequently rise by more than 1/24. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, k ≤ m →
    (classicalRamsey (m + 1) (m + 1) : ℝ) / (classicalRamsey m m : ℝ) ≤ (classicalRamsey (k + 1) (k + 1) : ℝ) / (classicalRamsey k k : ℝ) + 1 / 24

/-- The second single-coordinate growth factor is at most 5/4 times the first. -/
def H3 : Prop :=
  ∀ᶠ k : ℕ in atTop, (classicalRamsey (k + 1) (k + 1) : ℝ) * (classicalRamsey k k : ℝ) ≤ 5 / 4 * ((classicalRamsey (k + 1) k : ℝ)) ^ 2

lemma diag_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (classicalRamsey k k : ℝ) := by
  have h := R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hk
  exact_mod_cast (show 0 < classicalRamsey k k by omega)

lemma large_step (h : H1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, k ≤ m ∧ 4 / 3 < (classicalRamsey (m + 1) (m + 1) : ℝ) / (classicalRamsey m m : ℝ) := by
  by_contra! hsmall
  let C := (classicalRamsey k k : ℝ) / (4 / 3 : ℝ) ^ k
  obtain ⟨n, hn, hlarge⟩ := h C k
  apply hlarge.not_ge
  clear hlarge
  induction n, hn using Nat.le_induction with
  | base =>
    exact le_of_eq (div_mul_cancel₀ ((classicalRamsey k k : ℝ)) (by positivity : (4 / 3 : ℝ) ^ k ≠ 0)).symm
  | succ m hm ih =>
    have hu := (div_le_iff₀ (diag_pos (hk.trans hm))).mp (hsmall m hm)
    rw [pow_succ]
    linarith

lemma graph_below {n a b : ℕ} (hn : n < classicalRamsey a b) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree a ∧ Gᶜ.CliqueFree b := by
  by_contra h
  apply hn.not_ge
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro G
  have hg : ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b) := fun p => h ⟨G, p⟩
  simpa only [not_and_or, not_cliqueFree_iff_top_isContained] using hg

theorem main : H1 → H2 → H3 → OMA.R_Erdos1030_erdos_1030_R1.H2 := by
  intro h1 h2 h3
  refine ⟨1 / 100, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h2, h3] with k hk hosc hmid
  obtain ⟨m, hm, hr⟩ := large_step h1 k hk
  have hd := diag_pos hk
  have hratio : 31 / 24 < (classicalRamsey (k + 1) (k + 1) : ℝ) / (classicalRamsey k k : ℝ) := by linarith [hosc m hm]
  have hl := mul_lt_mul_of_pos_right ((lt_div_iff₀ hd).mp hratio) hd
  have hb : 0 ≤ (classicalRamsey (k + 1) k : ℝ) := by positivity
  have hgap : (1 + 1 / 100) * (classicalRamsey k k : ℝ) < (classicalRamsey (k + 1) k : ℝ) := by
    by_contra! hle
    have hs := pow_le_pow_left₀ hb hle 2
    nlinarith [sq_pos_of_pos hd]
  apply graph_below
  exact (Nat.floor_lt (by positivity)).mpr hgap

end OMA.R_Erdos1030_erdos_1030_R1_H2_R2
