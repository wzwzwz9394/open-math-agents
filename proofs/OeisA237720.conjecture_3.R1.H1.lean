import OMAReductions.R_OeisA237720_conjecture_3_R1

/-! Each case is settled by a bounded search evaluated in the kernel: witnesses are found by scanning and primality is decided by trial division, so no witness table is stored. The range is cut into chunks to bound kernel memory. -/

def OMA.f (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => p < d * d || p % d != 0 && f p k (d + 1)

theorem OMA.hf {p} : ∀ {k d}, f p k d → ∀ m, d ≤ m → m * m ≤ p → ¬m ∣ p
  | 0, _, h => by simp [f] at h
  | k + 1, d, h => fun m a b c => by
    simp only [f, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with h | h
    · nlinarith
    · rcases a.eq_or_lt with rfl | a
      · exact h.1 (Nat.mod_eq_zero_of_dvd c)
      · exact hf h.2 m a b c

theorem OMA.hp {p} (h : 1 < p ∧ f p p 2) : p.Prime :=
  Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b => hf h.2 m a (Nat.le_sqrt.1 b)⟩

def OMA.g (n : ℕ) : Bool := (List.range 50).any fun x => 1 < x && f x x 2 &&
  (List.range (2 * x + 2)).any fun j => x * x ≤ n + (x * x - n + j) && (x * x - n + j) < n &&
    n + (x * x - n + j) < (x + 1) * (x + 1) && 1 < (x * x - n + j) && f (x * x - n + j) (x * x - n + j) 2

theorem OMA.hg {n} (h : g n) : ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime := by
  simp only [g, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, -, ⟨h1, h2⟩, j, -, e⟩ := h
  exact ⟨_, hp ⟨e.1.2, e.2⟩, e.1.1.1.2, Nat.eq_sqrt.2 ⟨e.1.1.1.1, e.1.1.2⟩ ▸ hp ⟨h1, h2⟩⟩

set_option maxRecDepth 100000 in
theorem OMA.c0 : ∀ n < 253, 3 ≤ n → g n := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c1 : ∀ n < 503, 253 ≤ n → g n := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c2 : ∀ n < 753, 503 ≤ n → g n := by decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.c3 : ∀ n < 1003, 753 ≤ n → g n := by decide +kernel

open OMA in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_3_R1.H1 := by
  intro n a b
  refine hg ?_
  rcases lt_or_ge n 253 with u | u
  · exact c0 n u a
  rcases lt_or_ge n 503 with v | v
  · exact c1 n v u
  rcases lt_or_ge n 753 with w | w
  · exact c2 n w v
  exact c3 n (by omega) w
