-- Credit: @longvvy
import OMAReductions.R_rational_matrix_zero_word_polynomial_R1_H1_R1

open OMA.S_rational_matrix_zero_word_polynomial

section
variable {d m : ℕ} (A : Fin m → M d)

private lemma fold_sum :
    ∀ {n : ℕ} (f : Fin n → ℚ) (s : ℚ),
      Fin.foldl n (fun t i => t + f i) s = s + ∑ i, f i
  | 0, _, _ => by simp
  | n + 1, f, s => by
    rw [Fin.foldl_succ, fold_sum (fun i => f i.succ) (s + f 0), Fin.sum_univ_succ, add_assoc]

private lemma fold_prod (w : List (Fin m)) (P : M d) :
    Matrix.of (w.foldl (fun Q a => mul Q (A a)) P) =
      Matrix.of P * (w.map (fun a => Matrix.of (A a))).prod := by
  have hmul (Q R : M d) : Matrix.of (mul Q R) = Matrix.of Q * Matrix.of R := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, mul, fold_sum, zero_add]
  induction w generalizing P with
  | nil => simp
  | cons a w ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, hmul, Matrix.mul_assoc]

private def Kills (w : List (Fin m)) (i : Fin d) : Prop := ∀ j, word A w i j = 0

variable (hr : ∀ a i j k, A a i j ≠ 0 → A a i k ≠ 0 → j = k)
include hr

-- A nonzero row of the first letter selects a single row of the suffix product.
private lemma kills_cons (a : Fin m) (w : List (Fin m)) (i : Fin d) :
    Kills A (a :: w) i ↔ ∀ k, A a i k ≠ 0 → Kills A w k := by
  have h1 : Matrix.of (one d) = (1 : Matrix (Fin d) (Fin d) ℚ) := by
    ext x y
    simp [one, Matrix.one_apply]
  have h : Matrix.of (word A (a :: w)) = Matrix.of (A a) * Matrix.of (word A w) := by
    simp only [word, fold_prod, h1, Matrix.one_mul, List.map_cons, List.prod_cons]
  change (∀ j, Matrix.of (word A (a :: w)) i j = 0) ↔ _
  rw [h]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  constructor
  · intro hz k hk j
    specialize hz j
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun l _ hl =>
      mul_eq_zero_of_left (Classical.byContradiction fun hn => hl (hr a i l k hn hk)) _)] at hz
    exact (mul_eq_zero.mp hz).resolve_left hk
  · intro hz j
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : A a i k = 0
    · simp [hk]
    · simp [hz k hk j]

-- Until all rows can be killed, each extra letter makes at least one new row killable.
private lemma short_kill (hz : ∃ w, IsZero (word A w)) (i : Fin d) :
    ∃ w : List (Fin m), w.length ≤ d ∧ Kills A w i := by
  classical
  let S := fun n : ℕ => Finset.univ.filter (fun x => ∃ w : List (Fin m),
    w.length ≤ n ∧ Kills A w x)
  have mem (n : ℕ) (x : Fin d) : x ∈ S n ↔ ∃ w : List (Fin m), w.length ≤ n ∧ Kills A w x := by
    simp [S]
  have grow (n : ℕ) (hn : n ≤ d) : n ≤ (S n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have mono : S n ⊆ S (n + 1) := by
        intro x hx
        obtain ⟨v, hv, hvx⟩ := (mem n x).mp hx
        exact (mem _ _).mpr ⟨v, Nat.le_succ_of_le hv, hvx⟩
      by_cases hs : S (n + 1) ⊆ S n
      · have closed (w : List (Fin m)) (x : Fin d) (hw : Kills A w x) : x ∈ S n := by
          induction w generalizing x with
          | nil => exact (mem n x).mpr ⟨[], Nat.zero_le _, hw⟩
          | cons a w ihw =>
            apply hs
            apply (mem _ _).mpr
            by_cases he : ∃ k, A a x k ≠ 0
            · obtain ⟨k, hk⟩ := he
              obtain ⟨v, hv, hvk⟩ := (mem n k).mp (ihw k ((kills_cons A hr a w x).mp hw k hk))
              refine ⟨a :: v, Nat.succ_le_succ hv, (kills_cons A hr a v x).mpr ?_⟩
              intro l hl
              rwa [hr a x l k hl hk]
            · exact ⟨[a], Nat.succ_le_succ (Nat.zero_le _),
                (kills_cons A hr a [] x).mpr fun k hk => (he ⟨k, hk⟩).elim⟩
        obtain ⟨w, hw⟩ := hz
        have sub : Finset.univ ⊆ S n := fun x _ => closed w x (hw x)
        have hcard := Finset.card_le_card sub
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        exact hn.trans (hcard.trans (Finset.card_le_card mono))
      · exact lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨mono, hs⟩)
  have hall : S d = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simpa using grow d le_rfl)
  exact (mem d i).mp (by rw [hall]; exact Finset.mem_univ _)

-- A suffix preserves zero rows. Each remaining row has at most one current state.
private lemma kill_all (hz : ∃ w, IsZero (word A w)) (s : Finset (Fin d)) :
    ∃ w : List (Fin m), w.length ≤ s.card * d ∧ ∀ i ∈ s, Kills A w i := by
  have keep (u v : List (Fin m)) (i : Fin d) (hu : Kills A u i) : Kills A (u ++ v) i := by
    induction u generalizing i with
    | nil => specialize hu i; simp [word, one] at hu
    | cons a u ih =>
      exact (kills_cons A hr a (u ++ v) i).mpr fun k hk =>
        ih k ((kills_cons A hr a u i).mp hu k hk)
  have extendRow (u : List (Fin m)) (i : Fin d) :
      ∃ v : List (Fin m), v.length ≤ d ∧ Kills A (u ++ v) i := by
    induction u generalizing i with
    | nil => exact short_kill A hr hz i
    | cons a u ih =>
      by_cases he : ∃ k, A a i k ≠ 0
      · obtain ⟨k, hk⟩ := he
        obtain ⟨v, hv, hkill⟩ := ih k
        refine ⟨v, hv, (kills_cons A hr a (u ++ v) i).mpr ?_⟩
        intro l hl
        rwa [hr a i l k hl hk]
      · refine ⟨[], Nat.zero_le _, ?_⟩
        rw [List.append_nil]
        exact (kills_cons A hr a u i).mpr fun k hk => (he ⟨k, hk⟩).elim
  induction s using Finset.induction_on with
  | empty => exact ⟨[], Nat.zero_le _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hkill⟩ := ih
    obtain ⟨v, hv, hvk⟩ := extendRow u i
    refine ⟨u ++ v, ?_, fun j hj => ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem hi, Nat.succ_mul]
      exact Nat.add_le_add hu hv
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hvk
      · exact keep u v j (hkill j hj)

end

theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R1_H1_R1.H1 := by
  refine ⟨1, 2, ?_⟩
  intro d m A _ _ _ _ hr hz
  obtain ⟨w, hw, hkill⟩ := kill_all A hr hz Finset.univ
  exact ⟨w, by simpa [sq] using hw, fun i => hkill i (Finset.mem_univ _)⟩
