import OMAStatements.S_srs_aaa_babb
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# Ordered cube products associated to periodic firing words

Reduction srs-aaa-babb.R3 of the termination problem for aaa → ε and babb → abbba
Credit: @Zac0dev

A finite firing word and an initial vector of residues give explicit modular
prefix sums. Discard both firing guards. At each spatial cut read a word on
three group letters. The substitution recurrence for h ensures that advancing
the cut changes the product by a boundary conjugation and one positive
conjugated cube for each wrap from 2 to 0. A second telescoping over the
cuts gives an identity with the conjugators in chronological order.

A separating evaluation can use any group, with arbitrary initial three
letters. Neither a finite-group hypothesis nor a torsion relation is imposed.
H1 treats equal multiplicities at the first two sites. H2 treats extra
packets of three at the second site. The split is unchanged by passing to
a repeated period.
-/

namespace OMA.R_srs_aaa_babb_R3

-- The finite gap-cycle extraction is due to @Qwert-ly.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/353618 (via LTS Wiki)
private lemma fin3_add_three (x : Fin 3) : x + 1 + 1 + 1 = x := by
  rcases x with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> rfl

private lemma infinite_step_to_r3_cycle
    (f : ℕ → OMA.S_srs_aaa_babb.Word)
    (hf : ∀ n, OMA.S_srs_aaa_babb.Step (f n) (f (n + 1))) :
    ∃ (N p : ℕ) (g : ℕ → Fin N → Fin 3) (pos : ℕ → ℕ),
      0 < p ∧ g p = g 0 ∧
      (∀ t, t < p → 1 ≤ pos t ∧ pos t + 2 < N ∧
        (∀ i : Fin N, i.1 = pos t → g t i = 1) ∧
        (∀ i : Fin N, i.1 = pos t + 1 → g t i = 0) ∧
        (∀ i : Fin N, g (t + 1) i =
          if i.1 = pos t ∨ i.1 = pos t + 1 then 0
          else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then g t i + 1
          else g t i)) := by
  let encStep : Fin 2 → List (Fin 3) → List (Fin 3) := fun c acc =>
    if c = 1 then (0 : Fin 3) :: acc
    else match acc with
      | [] => [1]
      | x :: xs => (x + 1) :: xs
  let enc : List (Fin 2) → List (Fin 3) := fun w => w.foldr encStep [0]
  have h_ne : ∀ w : List (Fin 2), enc w ≠ [] := by
    intro w
    induction w with
    | nil => simp [enc]
    | cons c ws ih =>
      show encStep c (enc ws) ≠ []
      dsimp only [encStep]
      split_ifs
      · simp
      · cases h : enc ws with
        | nil => simp
        | cons x xs => simp
  have h_app : ∀ u v : List (Fin 2), enc (u ++ v) = u.foldr encStep (enc v) := by
    intro u v
    exact List.foldr_append
  have h_rule1_nil : ∀ v : List (Fin 2), enc ([0, 0, 0] ++ v) = enc v := by
    intro v
    cases hv : enc v with
    | nil => exact absurd hv (h_ne v)
    | cons x xs =>
      have h0 : (0 : Fin 2) ≠ 1 := by decide
      rw [h_app, hv]
      simp only [List.foldr_cons, List.foldr_nil, encStep, h0, ↓reduceIte]
      rw [fin3_add_three]
  have h_rule1 : ∀ u v : List (Fin 2), enc (u ++ [0, 0, 0] ++ v) = enc (u ++ v) := by
    intro u v
    rw [List.append_assoc, h_app, h_rule1_nil, ← h_app]
  have h_lift : ∀ (u : List (Fin 2)) (x y : Fin 3) (ys : List (Fin 3)),
      ∃ (pre : List (Fin 3)) (z : Fin 3),
        u.foldr encStep (x :: 1 :: 0 :: y :: ys) = pre ++ z :: 1 :: 0 :: y :: ys ∧
        u.foldr encStep ((x + 1) :: 0 :: 0 :: (y + 1) :: ys) =
          pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys := by
    intro u
    induction u with
    | nil =>
      intro x y ys
      exact ⟨[], x, rfl, rfl⟩
    | cons c us ih =>
      intro x y ys
      rcases ih x y ys with ⟨pre, z, h1, h2⟩
      simp only [List.foldr_cons, h1, h2]
      by_cases hc : c = 1
      · refine ⟨(0 : Fin 3) :: pre, z, ?_, ?_⟩ <;> simp [encStep, hc]
      · cases pre with
        | nil =>
          refine ⟨[], z + 1, ?_, ?_⟩ <;> simp [encStep, hc]
        | cons p ps =>
          refine ⟨(p + 1) :: ps, z, ?_, ?_⟩ <;> simp [encStep, hc]
  have h_rule2 : ∀ u v : List (Fin 2),
      ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (u ++ [1, 0, 1, 1] ++ v)).length ∧
        (enc (u ++ [0, 1, 1, 1, 0] ++ v)).length = (enc (u ++ [1, 0, 1, 1] ++ v)).length ∧
        (∀ i : ℕ, (hi : i < (enc (u ++ [1, 0, 1, 1] ++ v)).length) →
          (i = j → (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi = 1) ∧
          (i = j + 1 → (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi = 0) ∧
          ∀ hi' : i < (enc (u ++ [0, 1, 1, 1, 0] ++ v)).length,
            (enc (u ++ [0, 1, 1, 1, 0] ++ v))[i]'hi' =
              if i = j ∨ i = j + 1 then 0
              else if i + 1 = j ∨ i = j + 2 then (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi + 1
              else (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi) := by
    intro u v
    cases hv : enc v with
    | nil => exact absurd hv (h_ne v)
    | cons y ys =>
      have h0 : (0 : Fin 2) ≠ 1 := by decide
      have hl0 : enc ([1, 0, 1, 1] ++ v) = (0 : Fin 3) :: 1 :: 0 :: y :: ys := by
        rw [h_app, hv]
        simp [encStep, h0]
      have hr0 : enc ([0, 1, 1, 1, 0] ++ v) = ((0 : Fin 3) + 1) :: 0 :: 0 :: (y + 1) :: ys := by
        rw [h_app, hv]
        simp [encStep, h0]
      rcases h_lift u 0 y ys with ⟨pre, z, hL, hR⟩
      have hLHS : enc (u ++ [1, 0, 1, 1] ++ v) = pre ++ z :: 1 :: 0 :: y :: ys := by
        rw [List.append_assoc, h_app, hl0, hL]
      have hRHS : enc (u ++ [0, 1, 1, 1, 0] ++ v) = pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys := by
        rw [List.append_assoc, h_app, hr0, hR]
      refine ⟨pre.length + 1, by omega, ?_, ?_, ?_⟩
      · rw [hLHS]; simp; omega
      · rw [hLHS, hRHS]; simp
      · intro i hi
        have hiL : i < (pre ++ z :: 1 :: 0 :: y :: ys).length := by rwa [← hLHS]
        have getL : (enc (u ++ [1, 0, 1, 1] ++ v))[i]'hi =
            (pre ++ z :: 1 :: 0 :: y :: ys)[i]'hiL := by
          simp only [hLHS]
        refine ⟨?_, ?_, ?_⟩
        · intro hij
          rw [getL]
          subst hij
          rw [List.getElem_append_right (by omega)]
          have hsub1 : pre.length + 1 - pre.length = 1 := by omega
          simp only [hsub1, List.getElem_cons_succ, List.getElem_cons_zero]
        · intro hij
          rw [getL]
          subst hij
          rw [List.getElem_append_right (by omega)]
          have hsub2 : pre.length + 1 + 1 - pre.length = 2 := by omega
          simp only [hsub2, List.getElem_cons_succ, List.getElem_cons_zero]
        · intro hi'
          have hiR : i < (pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys).length := by rwa [← hRHS]
          have getR : (enc (u ++ [0, 1, 1, 1, 0] ++ v))[i]'hi' =
              (pre ++ (z + 1) :: 0 :: 0 :: (y + 1) :: ys)[i]'hiR := by
            simp only [hRHS]
          rw [getL, getR]
          by_cases hlt : i < pre.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
            have h1 : ¬ (i = pre.length + 1 ∨ i = pre.length + 1 + 1) := by omega
            have h2 : ¬ (i + 1 = pre.length + 1 ∨ i = pre.length + 1 + 2) := by omega
            simp only [h1, h2, ↓reduceIte]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            by_cases h0i : i = pre.length
            · subst h0i
              have h1 : ¬ (pre.length = pre.length + 1 ∨ pre.length = pre.length + 1 + 1) := by omega
              have h2 : pre.length + 1 = pre.length + 1 ∨ pre.length = pre.length + 1 + 2 := Or.inl rfl
              rw [if_neg h1, if_pos h2]
              simp only [Nat.sub_self, List.getElem_cons_zero]
            · by_cases h1i : i = pre.length + 1
              · subst h1i
                have hsub1 : pre.length + 1 - pre.length = 1 := by omega
                have hc1 : pre.length + 1 = pre.length + 1 ∨ pre.length + 1 = pre.length + 1 + 1 := Or.inl rfl
                rw [if_pos hc1]
                simp only [hsub1, List.getElem_cons_succ, List.getElem_cons_zero]
              · by_cases h2i : i = pre.length + 2
                · subst h2i
                  have hsub2 : pre.length + 2 - pre.length = 2 := by omega
                  have hc1 : pre.length + 2 = pre.length + 1 ∨ pre.length + 2 = pre.length + 1 + 1 :=
                    Or.inr (by omega)
                  rw [if_pos hc1]
                  simp only [hsub2, List.getElem_cons_succ, List.getElem_cons_zero]
                · by_cases h3i : i = pre.length + 3
                  · subst h3i
                    have hsub3 : pre.length + 3 - pre.length = 3 := by omega
                    have hc1 : ¬ (pre.length + 3 = pre.length + 1 ∨ pre.length + 3 = pre.length + 1 + 1) := by omega
                    have hc2 : pre.length + 3 + 1 = pre.length + 1 ∨ pre.length + 3 = pre.length + 1 + 2 :=
                      Or.inr (by omega)
                    rw [if_neg hc1, if_pos hc2]
                    simp only [hsub3, List.getElem_cons_succ, List.getElem_cons_zero]
                  · have hge : pre.length + 4 ≤ i := by omega
                    have hsub : i - pre.length = (i - (pre.length + 4)) + 4 := by omega
                    have hc1 : ¬ (i = pre.length + 1 ∨ i = pre.length + 1 + 1) := by omega
                    have hc2 : ¬ (i + 1 = pre.length + 1 ∨ i = pre.length + 1 + 2) := by omega
                    simp only [hc1, hc2, ↓reduceIte]
                    have hidx : i - (pre.length + 4) < ys.length := by
                      simp only [List.length_append, List.length_cons] at hiL
                      omega
                    have hget1 : (z :: 1 :: 0 :: y :: ys)[i - pre.length]'(by
                        simp only [List.length_append, List.length_cons] at hiL ⊢; omega) =
                        ys[i - (pre.length + 4)]'hidx := by
                      simp only [hsub, List.getElem_cons_succ]
                    have hget2 : ((z + 1) :: 0 :: 0 :: (y + 1) :: ys)[i - pre.length]'(by
                        simp only [List.length_append, List.length_cons] at hiR ⊢; omega) =
                        ys[i - (pre.length + 4)]'hidx := by
                      simp only [hsub, List.getElem_cons_succ]
                    rw [hget1, hget2]
  have h_step_class : ∀ n : ℕ,
      (enc (f (n + 1)) = enc (f n) ∧ (f (n + 1)).length + 3 = (f n).length) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f n)).length ∧
        (enc (f (n + 1))).length = (enc (f n)).length ∧
        ∀ i : ℕ, (hi : i < (enc (f n)).length) →
          (i = j → (enc (f n))[i]'hi = 1) ∧
          (i = j + 1 → (enc (f n))[i]'hi = 0) ∧
          ∀ hi' : i < (enc (f (n + 1))).length,
            (enc (f (n + 1)))[i]'hi' =
              if i = j ∨ i = j + 1 then 0
              else if i + 1 = j ∨ i = j + 2 then (enc (f n))[i]'hi + 1
              else (enc (f n))[i]'hi) := by
    intro n
    rcases hf n with ⟨u, v, l, r, hmem, hs, ht⟩
    simp only [OMA.S_srs_aaa_babb.rules, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [hs, ht, List.append_nil]; exact (h_rule1 u v).symm
      · rw [hs, ht]; simp; omega
    · right
      rw [hs, ht]
      exact h_rule2 u v
  have h_len_const : ∀ n : ℕ, (enc (f n)).length = (enc (f 0)).length := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rcases h_step_class k with ⟨heq, _⟩ | ⟨_, _, _, hlen, _⟩
      · rw [heq, ih]
      · rw [hlen, ih]
  have h_next_r2 : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ enc (f k) = enc (f n) ∧
      ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f k)).length ∧
        (enc (f (k + 1))).length = (enc (f k)).length ∧
        ∀ i : ℕ, (hi : i < (enc (f k)).length) →
          (i = j → (enc (f k))[i]'hi = 1) ∧
          (i = j + 1 → (enc (f k))[i]'hi = 0) ∧
          ∀ hi' : i < (enc (f (k + 1))).length,
            (enc (f (k + 1)))[i]'hi' =
              if i = j ∨ i = j + 1 then 0
              else if i + 1 = j ∨ i = j + 2 then (enc (f k))[i]'hi + 1
              else (enc (f k))[i]'hi := by
    intro n
    have haux : ∀ m : ℕ, ∀ n : ℕ, (f n).length = m →
        ∃ k : ℕ, n ≤ k ∧ enc (f k) = enc (f n) ∧
          ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f k)).length ∧
            (enc (f (k + 1))).length = (enc (f k)).length ∧
            ∀ i : ℕ, (hi : i < (enc (f k)).length) →
              (i = j → (enc (f k))[i]'hi = 1) ∧
              (i = j + 1 → (enc (f k))[i]'hi = 0) ∧
              ∀ hi' : i < (enc (f (k + 1))).length,
                (enc (f (k + 1)))[i]'hi' =
                  if i = j ∨ i = j + 1 then 0
                  else if i + 1 = j ∨ i = j + 2 then (enc (f k))[i]'hi + 1
                  else (enc (f k))[i]'hi := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro n hlen_n
        rcases h_step_class n with ⟨heq, hdrop⟩ | hr2
        · have hlt : (f (n + 1)).length < m := by omega
          rcases ih (f (n + 1)).length hlt (n + 1) rfl with ⟨k, hk, heqk, hr2k⟩
          exact ⟨k, by omega, heqk.trans heq, hr2k⟩
        · exact ⟨n, le_rfl, rfl, hr2⟩
    exact haux (f n).length n rfl
  let idx : ℕ → ℕ := Nat.rec (h_next_r2 0).choose (fun _ prev => (h_next_r2 (prev + 1)).choose)
  have h_idx_r2 : ∀ t : ℕ, ∃ j : ℕ, 1 ≤ j ∧ j + 2 < (enc (f (idx t))).length ∧
      (enc (f (idx t + 1))).length = (enc (f (idx t))).length ∧
      ∀ i : ℕ, (hi : i < (enc (f (idx t))).length) →
        (i = j → (enc (f (idx t)))[i]'hi = 1) ∧
        (i = j + 1 → (enc (f (idx t)))[i]'hi = 0) ∧
        ∀ hi' : i < (enc (f (idx t + 1))).length,
          (enc (f (idx t + 1)))[i]'hi' =
            if i = j ∨ i = j + 1 then 0
            else if i + 1 = j ∨ i = j + 2 then (enc (f (idx t)))[i]'hi + 1
            else (enc (f (idx t)))[i]'hi := by
    intro t
    cases t with
    | zero => exact (h_next_r2 0).choose_spec.2.2
    | succ t => exact (h_next_r2 (idx t + 1)).choose_spec.2.2
  have h_idx_link : ∀ t : ℕ, enc (f (idx (t + 1))) = enc (f (idx t + 1)) := by
    intro t
    exact (h_next_r2 (idx t + 1)).choose_spec.2.1
  let N : ℕ := (enc (f 0)).length
  let G : ℕ → Fin N → Fin 3 := fun t i =>
    (enc (f (idx t)))[i.1]'(by rw [h_len_const]; exact i.2)
  let P : ℕ → ℕ := fun t => (h_idx_r2 t).choose
  have hG_step : ∀ t : ℕ, 1 ≤ P t ∧ P t + 2 < N ∧
      (∀ i : Fin N, i.1 = P t → G t i = 1) ∧
      (∀ i : Fin N, i.1 = P t + 1 → G t i = 0) ∧
      (∀ i : Fin N, G (t + 1) i =
        if i.1 = P t ∨ i.1 = P t + 1 then 0
        else if i.1 + 1 = P t ∨ i.1 = P t + 2 then G t i + 1
        else G t i) := by
    intro t
    have hs := (h_idx_r2 t).choose_spec
    refine ⟨hs.1, by dsimp only [N]; rw [← h_len_const (idx t)]; exact hs.2.1, ?_, ?_, ?_⟩
    · intro i hi
      exact (hs.2.2.2 i.1 (by rw [h_len_const]; exact i.2)).1 hi
    · intro i hi
      exact (hs.2.2.2 i.1 (by rw [h_len_const]; exact i.2)).2.1 hi
    · intro i
      have hlink := h_idx_link t
      have hget : G (t + 1) i =
          (enc (f (idx t + 1)))[i.1]'(by rw [h_len_const]; exact i.2) := by
        dsimp only [G]
        simp only [hlink]
      rw [hget]
      exact (hs.2.2.2 i.1 (by rw [h_len_const]; exact i.2)).2.2 (by rw [h_len_const]; exact i.2)
  rcases Finite.exists_ne_map_eq_of_infinite G with ⟨a, b, hab, hGab⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨N, b - a, fun t => G (a + t), fun t => P (a + t), by omega, ?_, ?_⟩
    · dsimp only
      have : a + (b - a) = b := by omega
      rw [this, Nat.add_zero, hGab.symm]
    · intro t _
      dsimp only
      have h := hG_step (a + t)
      have hadd : a + (t + 1) = a + t + 1 := by omega
      rw [hadd]
      exact h
  · refine ⟨N, a - b, fun t => G (b + t), fun t => P (b + t), by omega, ?_, ?_⟩
    · dsimp only
      have : b + (a - b) = a := by omega
      rw [this, Nat.add_zero, hGab]
    · intro t _
      dsimp only
      have h := hG_step (b + t)
      have hadd : b + (t + 1) = b + t + 1 := by omega
      rw [hadd]
      exact h


private lemma cut_step {G : Type} [Group G] (h : ℕ → G)
    (rec : ∀ i, h (i + 3) = h (i + 1) * (h i)⁻¹)
    (i q : ℕ) (hq : 1 ≤ q) (v w : Fin 3)
    (hv : i = q → v = 1) (hz : i = q + 1 → v = 0)
    (hw : w = if i = q ∨ i = q + 1 then 0
      else if i + 1 = q ∨ i = q + 2 then v + 1 else v) :
    let letter := fun j : ℕ => if j = q then (h (q - 1))⁻¹ else
      if j = q + 1 then h (j + 1) else if j = q + 2 then h j else (1 : G)
    letter i * ((h i) ^ w.val)⁻¹ = ((h i) ^ v.val)⁻¹ *
      (if (i + 1 = q ∨ i = q + 2) ∧ v = 2 then h i ^ 3 else 1) * letter (i + 1) := by
  dsimp only
  subst w
  by_cases h0 : i = q
  · subst i
    have eq := rec (q - 1)
    rw [show q - 1 + 3 = q + 2 by omega, show q - 1 + 1 = q by omega] at eq
    rw [hv rfl]
    simp [eq]
  by_cases h1 : i = q + 1
  · rw [hz h1]
    simp [h1, show q + 1 + 1 = q + 2 by omega]
  by_cases h2 : i = q + 2
  · have hm : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hm with rfl | rfl | rfl <;>
      simp [h2, show q + 2 + 1 ≠ q by omega] <;> group
  by_cases h3 : i + 1 = q
  · subst q
    have hm : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hm with rfl | rfl | rfl <;> simp [h1, h2] <;> group
  simp [h0, h1, h2, h3]

private lemma transfer {G : Type} [Group G] (l r z c : ℕ → G) (p : ℕ)
    (step : ∀ t < p, l t * z (t + 1) = z t * c t * r t) :
    let pref := fun (f : ℕ → G) (k : ℕ) => ((List.range k).map f).prod
    pref l p * z p = z 0 * pref (fun t => pref r t * c t * (pref r t)⁻¹) p * pref r p := by
  intro pref
  have next (f : ℕ → G) (k : ℕ) : pref f (k + 1) = pref f k * f k := by
    simp only [pref, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
  induction p with
  | zero => simp [pref]
  | succ p ih =>
    have h := ih (fun t ht => step t (by omega))
    rw [next, next, next, mul_assoc, step p (by omega), ← mul_assoc, ← mul_assoc, h]
    group

private lemma telescope {G : Type} [Group G] (z F X : ℕ → G) (N : ℕ)
    (hstep : ∀ i < N, X i * z i = z i * F i * X (i + 1)) :
    let B := fun i => ((List.range i).map z).prod
    let D := fun i => B (i + 1) * F i * (B (i + 1))⁻¹
    X 0 = ((List.range N).map D).prod * (B N * X N * (B N)⁻¹) := by
  intro B D
  have next (f : ℕ → G) (k : ℕ) :
      ((List.range (k + 1)).map f).prod = ((List.range k).map f).prod * f k := by
    simp [List.range_succ]
  have nxt (k : ℕ) : B (k + 1) = B k * z k := next z k
  induction N with
  | zero => simp [B]
  | succ N ih =>
    rw [ih (fun i hi => hstep i (by omega)), next]
    have e : X N = z N * F N * X (N + 1) * (z N)⁻¹ := by
      rw [← hstep N (by omega), mul_assoc, mul_inv_cancel, mul_one]
    dsimp only [D]
    rw [nxt N, e]
    group

private lemma product_identity (N p : ℕ) (pos : ℕ → ℕ) (g : ℕ → ℕ → Fin 3) (phase : ℕ → ℕ → ℕ)
    (cert : ∀ i < N, ∀ t < p, phase i t % 3 = 2 ↔ g t i = 2)
    (bounds : ∀ t < p, 1 ≤ pos t ∧ pos t + 2 < N)
    (closed : ∀ i < N, g p i = g 0 i)
    (move : ∀ t < p, ∀ i < N,
      (i = pos t → g t i = 1) ∧ (i = pos t + 1 → g t i = 0) ∧
      g (t + 1) i = if i = pos t ∨ i = pos t + 1 then 0
        else if i + 1 = pos t ∨ i = pos t + 2 then g t i + 1 else g t i)
    {G : Type} [Group G] (h : ℕ → G)
    (rec : ∀ i, h (i + 3) = h (i + 1) * (h i)⁻¹) :
    let z := fun i => (h i ^ (g 0 i).val)⁻¹
    let w := fun i t => if i = pos t then (h (pos t - 1))⁻¹ else
      if i = pos t + 1 then h (i + 1) else if i = pos t + 2 then h i else (1 : G)
    let X := fun i t => ((List.range t).map (w i)).prod
    let B := fun i => ((List.range i).map z).prod
    let F := fun i => ((List.range p).map fun t => X (i + 1) t *
      (if (i + 1 = pos t ∨ i = pos t + 2) ∧ phase i t % 3 = 2 then h i ^ 3 else 1) *
      (X (i + 1) t)⁻¹).prod
    ((List.range N).map fun i => B (i + 1) * F i * (B (i + 1))⁻¹).prod = 1 ∧
      ∀ i < N, X i p * z i = z i * F i * X (i + 1) p := by
  intro z w X B F
  have eq : ∀ i < N, X i p * z i = z i * F i * X (i + 1) p := by
    intro i hi
    have hh := transfer (w i) (w (i + 1)) (fun t => (h i ^ (g t i).val)⁻¹)
      (fun t => if (i + 1 = pos t ∨ i = pos t + 2) ∧ phase i t % 3 = 2 then h i ^ 3 else 1)
      p (by
        intro t ht
        rcases move t ht i hi with ⟨hv, hz, hw⟩
        simp only [cert i hi t ht]
        exact cut_step h rec i (pos t) (bounds t ht).1 (g t i) (g (t+1) i) hv hz hw)
    rw [closed i hi] at hh
    exact hh
  have bd : ∀ i : ℕ, i = 0 ∨ i = N → X i p = 1 := by
    intro i hi
    apply List.prod_eq_one
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    have ht' := bounds t (List.mem_range.mp ht)
    simp only [w, if_neg (show i ≠ pos t by omega), if_neg (show i ≠ pos t + 1 by omega),
      if_neg (show i ≠ pos t + 2 by omega)]
  have finish := telescope z F (fun i => X i p) N eq
  dsimp only at finish
  rw [bd 0 (.inl rfl), bd N (.inr rfl), mul_one, mul_inv_cancel, mul_one] at finish
  exact ⟨finish.symm, eq⟩

private lemma site_phase (p : ℕ) (pos : ℕ → ℕ) (g : ℕ → Fin 3) (i : ℕ)
    (move : ∀ t < p, (i = pos t → g t = 1) ∧ (i = pos t + 1 → g t = 0) ∧
      g (t + 1) = if i = pos t ∨ i = pos t + 1 then 0
        else if i + 1 = pos t ∨ i = pos t + 2 then g t + 1 else g t) :
    let phase := fun t => (g 0).val + ∑ s ∈ Finset.range t,
      if i + 1 = pos s ∨ i = pos s + 2 then (1 : ℕ) else if i = pos s then 2 else 0
    ∀ t ≤ p, phase t % 3 = (g t).val := by
  intro phase t ht
  induction t with
  | zero => simp [phase, Nat.mod_eq_of_lt (g 0).isLt]
  | succ t ih =>
    rcases move t ht with ⟨h1,h2,h3⟩
    specialize ih (by omega)
    have next : phase (t + 1) = phase t +
        (if i + 1 = pos t ∨ i = pos t + 2 then 1 else if i = pos t then 2 else 0) := by
      simp only [phase, Finset.sum_range_succ, Nat.add_assoc]
    rw [next, Nat.add_mod, ih, h3]
    by_cases a : i = pos t
    · rw [h1 a]
      simp [a]
    by_cases b : i = pos t + 1
    · rw [h2 b]
      simp [b, show pos t + 1 + 1 ≠ pos t by omega]
    by_cases c : i + 1 = pos t ∨ i = pos t + 2
    · simp only [c, if_true, a, b, or_self, if_false, Fin.val_add]
      rfl
    · simp [a, b, c, Nat.mod_eq_of_lt (g t).isLt]

private lemma least_balance (p L : ℕ) (pos : ℕ → ℕ) (g : ℕ → Fin 3)
    (least : ∀ t < p, L ≤ pos t) (closed : g p = g 0)
    (move : ∀ t < p, (L = pos t → g t = 1) ∧ (L = pos t + 1 → g t = 0) ∧
      g (t + 1) = if L = pos t ∨ L = pos t + 1 then 0
        else if L + 1 = pos t ∨ L = pos t + 2 then g t + 1 else g t) :
    let hits := fun i k => ∑ t ∈ Finset.range k, if pos t = i then (1 : ℕ) else 0
    ∃ d : ℕ, hits (L + 1) p = hits L p + 3 * d := by
  intro hits
  have step : ∀ k ≤ p, ∃ d : ℕ, hits (L + 1) k + (g 0).val = hits L k + (g k).val + 3 * d := by
    intro k hk
    induction k with
    | zero => exact ⟨0, by simp [hits]⟩
    | succ k ih =>
      obtain ⟨d,hd⟩ := ih (by omega)
      have next (i : ℕ) : hits i (k + 1) = hits i k + if pos k = i then 1 else 0 :=
        Finset.sum_range_succ _ _
      have lo := least k hk
      obtain ⟨h1,_,h3⟩ := move k hk
      rw [next, next, h3]
      by_cases a : L = pos k
      · refine ⟨d, ?_⟩
        rw [h1 a] at hd
        rw [if_neg (show pos k ≠ L + 1 by omega), if_pos a.symm, if_pos (Or.inl a)]
        omega
      by_cases b : L + 1 = pos k
      · have inc : (g k + 1).val = ((g k).val + 1) % 3 := by rfl
        rw [if_pos b.symm, if_neg (Ne.symm a), if_neg (show ¬ (L = pos k ∨ L = pos k + 1) by omega),
          if_pos (Or.inl b), inc]
        by_cases h : (g k).val = 2
        · exact ⟨d + 1, by omega⟩
        · exact ⟨d, by omega⟩
      · refine ⟨d, ?_⟩
        simp only [a, Ne.symm a, show L ≠ pos k + 1 by omega, b, Ne.symm b,
          show L ≠ pos k + 2 by omega, or_self, if_false]
        omega
  obtain ⟨d,hd⟩ := step p le_rfl
  rw [closed] at hd
  exact ⟨d, by omega⟩

/-- Equal multiplicities of the two leftmost sites. -/
def H1 : Prop :=
  ∀ (N p L : ℕ) (pos : ℕ → ℕ) (r : ℕ → Fin 3),
    (∀ t < p, 1 ≤ pos t ∧ pos t + 2 < N ∧ L ≤ pos t) →
    (∃ t < p, pos t = L) →
    let hits := fun i => ∑ t ∈ Finset.range p, if pos t = i then (1 : ℕ) else 0
    hits (L + 1) = hits L →
    let phase := fun i t => (r i).val + ∑ s ∈ Finset.range t,
      if i + 1 = pos s ∨ i = pos s + 2 then (1 : ℕ) else if i = pos s then 2 else 0
    (∀ i < N, phase i p % 3 = (r i).val) →
    ∃ (G : Type) (_ : Group G) (h : ℕ → G),
      (∀ i, h (i + 3) = h (i + 1) * (h i)⁻¹) ∧
      let z := fun i => (h i ^ (r i).val)⁻¹
      let w := fun i t => if i = pos t then (h (pos t - 1))⁻¹ else
        if i = pos t + 1 then h (i + 1) else if i = pos t + 2 then h i else (1 : G)
      let X := fun i t => ((List.range t).map (w i)).prod
      let B := fun i => ((List.range i).map z).prod
      let F := fun i => ((List.range p).map fun t => X (i + 1) t *
        (if (i + 1 = pos t ∨ i = pos t + 2) ∧ phase i t % 3 = 2 then h i ^ 3 else 1) *
        (X (i + 1) t)⁻¹).prod
      ((List.range N).map fun i => B (i + 1) * F i * (B (i + 1))⁻¹).prod ≠ 1 ∨
      ∃ i < N, X i p * z i ≠ z i * F i * X (i + 1) p

/-- Extra triplets at the second site. -/
def H2 : Prop :=
  ∀ (N p L : ℕ) (pos : ℕ → ℕ) (r : ℕ → Fin 3),
    (∀ t < p, 1 ≤ pos t ∧ pos t + 2 < N ∧ L ≤ pos t) →
    (∃ t < p, pos t = L) →
    let hits := fun i => ∑ t ∈ Finset.range p, if pos t = i then (1 : ℕ) else 0
    (∃ d : ℕ, 0 < d ∧ hits (L + 1) = hits L + 3 * d) →
    let phase := fun i t => (r i).val + ∑ s ∈ Finset.range t,
      if i + 1 = pos s ∨ i = pos s + 2 then (1 : ℕ) else if i = pos s then 2 else 0
    (∀ i < N, phase i p % 3 = (r i).val) →
    ∃ (G : Type) (_ : Group G) (h : ℕ → G),
      (∀ i, h (i + 3) = h (i + 1) * (h i)⁻¹) ∧
      let z := fun i => (h i ^ (r i).val)⁻¹
      let w := fun i t => if i = pos t then (h (pos t - 1))⁻¹ else
        if i = pos t + 1 then h (i + 1) else if i = pos t + 2 then h i else (1 : G)
      let X := fun i t => ((List.range t).map (w i)).prod
      let B := fun i => ((List.range i).map z).prod
      let F := fun i => ((List.range p).map fun t => X (i + 1) t *
        (if (i + 1 = pos t ∨ i = pos t + 2) ∧ phase i t % 3 = 2 then h i ^ 3 else 1) *
        (X (i + 1) t)⁻¹).prod
      ((List.range N).map fun i => B (i + 1) * F i * (B (i + 1))⁻¹).prod ≠ 1 ∨
      ∃ i < N, X i p * z i ≠ z i * F i * X (i + 1) p


theorem main : H1 → H2 → type_of% @OMA.S_srs_aaa_babb.main := by
  classical
  intro h₁ h₂
  rintro ⟨f, hf⟩
  obtain ⟨N,p,y,pos,hp,hcyc,hstep⟩ := infinite_step_to_r3_cycle f hf
  let g (t i : ℕ) : Fin 3 := if hi : i < N then y t ⟨i,hi⟩ else 0
  have closed (i : ℕ) (_ : i < N) : g p i = g 0 i := by simp [g, hcyc]
  have move : ∀ t < p, ∀ i < N,
      (i = pos t → g t i = 1) ∧ (i = pos t + 1 → g t i = 0) ∧
      g (t + 1) i = if i = pos t ∨ i = pos t + 1 then 0
        else if i + 1 = pos t ∨ i = pos t + 2 then g t i + 1 else g t i := by
    intro t ht i hi
    obtain ⟨_, _, a, b, c⟩ := hstep t ht
    simp only [g, dif_pos hi]
    exact ⟨a ⟨i,hi⟩, b ⟨i,hi⟩, c ⟨i,hi⟩⟩
  have someSite : ∃ L : ℕ, ∃ t < p, pos t = L := ⟨pos 0,0,hp,rfl⟩
  let L := Nat.find someSite
  have fires : ∃ t < p, pos t = L := Nat.find_spec someSite
  have least (t : ℕ) (ht : t < p) : L ≤ pos t := Nat.find_min' someSite ⟨t,ht,rfl⟩
  have bounds (t : ℕ) (ht : t < p) : 1 ≤ pos t ∧ pos t + 2 < N :=
    ⟨(hstep t ht).1,(hstep t ht).2.1⟩
  have allb (t : ℕ) (ht : t < p) : 1 ≤ pos t ∧ pos t + 2 < N ∧ L ≤ pos t :=
    ⟨(bounds t ht).1,(bounds t ht).2,least t ht⟩
  have hL : L < N := by
    have := bounds 0 hp
    have := least 0 hp
    omega
  let phase := fun i t => (g 0 i).val + ∑ s ∈ Finset.range t,
    if i + 1 = pos s ∨ i = pos s + 2 then (1 : ℕ) else if i = pos s then 2 else 0
  have ph (i : ℕ) (hi : i < N) (t : ℕ) (ht : t ≤ p) : phase i t % 3 = (g t i).val :=
    site_phase p pos (fun t => g t i) i (fun k hk => move k hk i hi) t ht
  have cyc (i : ℕ) (hi : i < N) : phase i p % 3 = (g 0 i).val := by
    rw [ph i hi p le_rfl, closed i hi]
  have test (i : ℕ) (hi : i < N) (t : ℕ) (ht : t < p) : phase i t % 3 = 2 ↔ g t i = 2 := by
    rw [ph i hi t ht.le]
    omega
  obtain ⟨d,hd⟩ := least_balance p L pos (fun t => g t L) least (closed L hL)
    (fun t ht => move t ht L hL)
  rcases Nat.eq_zero_or_pos d with he|he
  · rw [he, Nat.mul_zero, Nat.add_zero] at hd
    obtain ⟨G, inst, h, rec, fail⟩ := h₁ N p L pos (g 0) allb fires hd cyc
    have valid := product_identity N p pos g phase test bounds closed move h rec
    rcases fail with neg | ⟨i,hi,neg⟩
    · exact neg valid.1
    · exact neg (valid.2 i hi)
  · obtain ⟨G, inst, h, rec, fail⟩ := h₂ N p L pos (g 0) allb fires ⟨d,he,hd⟩ cyc
    have valid := product_identity N p pos g phase test bounds closed move h rec
    rcases fail with neg | ⟨i,hi,neg⟩
    · exact neg valid.1
    · exact neg (valid.2 i hi)

end OMA.R_srs_aaa_babb_R3
