import OMAReductions.R_opg_p_vs_pspace_R2

/-!
# Proof of `opg-p-vs-pspace.R2.H1`: Zermelo-Kuhn Winning-Strategy Equivalence

Proves that for every referee `V : ℕ → Bool`, every round count `k : ℕ`, and every prefix
bit-history `bs : List Bool`, `gameVal V (2 * k) bs = true` holds iff the first player admits a
deterministic winning strategy `σ : List Bool → Bool` against all `k`-bit responses of the
second player.
-/

open OMA.S_opg_p_vs_pspace

private lemma gameVal_two_step (V : ℕ → Bool) (m : ℕ) (bs : List Bool) :
    gameVal V (m + 2) bs = true ↔
      ∃ x : Bool, ∀ y : Bool, gameVal V m (y :: x :: bs) = true := by
  rw [Bool.exists_bool]
  simp only [Bool.forall_bool, gameVal]
  cases gameVal V m (false :: false :: bs) <;>
    cases gameVal V m (true :: false :: bs) <;>
    cases gameVal V m (false :: true :: bs) <;>
    cases gameVal V m (true :: true :: bs) <;>
    simp

private lemma foldl_step_congr {σ₁ σ₂ : List Bool → Bool} {n : ℕ} {y : Bool}
    (hagree : ∀ acc : List Bool,
      n + 2 ≤ acc.length →
      acc.reverse[n + 1]? = some y →
      σ₁ acc = σ₂ acc) :
    ∀ (ys acc : List Bool),
      n + 2 ≤ acc.length →
      acc.reverse[n + 1]? = some y →
      ys.foldl (fun a z => z :: σ₁ a :: a) acc =
        ys.foldl (fun a z => z :: σ₂ a :: a) acc := by
  intro ys
  induction ys with
  | nil =>
    intro acc _ _
    rfl
  | cons z zs ih =>
    intro acc hlen hget
    simp only [List.foldl_cons]
    rw [hagree acc hlen hget]
    apply ih
    · simp only [List.length_cons]
      omega
    · simp only [List.reverse_cons]
      have hlt1 : n + 1 < acc.reverse.length := by
        rw [List.length_reverse]
        omega
      have hlt2 : n + 1 < (acc.reverse ++ [σ₂ acc]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [List.getElem?_append_left hlt2, List.getElem?_append_left hlt1]
      exact hget

private lemma reverse_cons_cons_getElem? (bs : List Bool) (x y : Bool) :
    (y :: x :: bs).reverse[bs.length + 1]? = some y := by
  simp only [List.reverse_cons]
  have hlen : (bs.reverse ++ [x]).length = bs.length + 1 := by
    simp only [List.length_append, List.length_reverse, List.length_singleton]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R2.H1 := by
  intro V k
  induction k with
  | zero =>
    intro bs
    simp only [Nat.mul_zero, gameVal]
    constructor
    · intro hV
      refine ⟨fun _ => false, fun ys hlen => ?_⟩
      have hnil : ys = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simpa using hV
    · rintro ⟨σ, hσ⟩
      simpa using hσ [] rfl
  | succ k ih =>
    intro bs
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, gameVal_two_step]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨σF, hσF⟩ := (ih (false :: x :: bs)).mp (hx false)
      obtain ⟨σT, hσT⟩ := (ih (true :: x :: bs)).mp (hx true)
      let σ : List Bool → Bool := fun acc =>
        if acc.length = bs.length then x
        else if acc.reverse[bs.length + 1]? = some true then σT acc
        else σF acc
      refine ⟨σ, fun ys hlen => ?_⟩
      cases ys with
      | nil => simp at hlen
      | cons y ys' =>
        have hlen' : ys'.length = k := by
          simp only [List.length_cons] at hlen
          omega
        have hσbs : σ bs = x := by
          dsimp only [σ]
          exact if_pos rfl
        simp only [List.foldl_cons, hσbs]
        cases y with
        | false =>
          have hcongr :
              ys'.foldl (fun a z => z :: σ a :: a) (false :: x :: bs) =
                ys'.foldl (fun a z => z :: σF a :: a) (false :: x :: bs) := by
            apply foldl_step_congr (n := bs.length) (y := false)
            · intro acc hacc hget
              have hne : acc.length ≠ bs.length := by omega
              have hnottrue : acc.reverse[bs.length + 1]? ≠ some true := by
                rw [hget]
                decide
              dsimp only [σ]
              rw [if_neg hne, if_neg hnottrue]
            · simp only [List.length_cons]
              omega
            · exact reverse_cons_cons_getElem? bs x false
          rw [hcongr]
          exact hσF ys' hlen'
        | true =>
          have hcongr :
              ys'.foldl (fun a z => z :: σ a :: a) (true :: x :: bs) =
                ys'.foldl (fun a z => z :: σT a :: a) (true :: x :: bs) := by
            apply foldl_step_congr (n := bs.length) (y := true)
            · intro acc hacc hget
              have hne : acc.length ≠ bs.length := by omega
              dsimp only [σ]
              rw [if_neg hne, if_pos hget]
            · simp only [List.length_cons]
              omega
            · exact reverse_cons_cons_getElem? bs x true
          rw [hcongr]
          exact hσT ys' hlen'
    · rintro ⟨σ, hσ⟩
      refine ⟨σ bs, fun y => (ih (y :: σ bs :: bs)).mpr ⟨σ, fun ys' hlen' => ?_⟩⟩
      have h := hσ (y :: ys') (by simp only [List.length_cons, hlen'])
      simpa only [List.foldl_cons] using h
