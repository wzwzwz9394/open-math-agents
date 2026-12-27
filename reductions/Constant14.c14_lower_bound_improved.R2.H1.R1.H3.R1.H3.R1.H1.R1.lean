import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1
import Mathlib.Tactic

/-!
Machines that extend one of the partial tables of the parent step, split at the next missing entry of the table into 4 groups.
A machine survives if it is still running after 47,176,870 steps. If it has a move that reads and writes a blank and enters
the start state, 47,176,866 steps are enough: such a machine can come from one that starts with up to four moves on the blank
tape, which an earlier reduction has cut off. States are numbered in the order of their first visit.
A certificate consists of two finite automata, one for each half of the tape, and a set of local configurations that contains
the start and is closed under the step of the machine.
A partial table is written as a number in base 21: digit `2 * q + a` is 0 for a missing entry, and `x + 1` when state `q`
reading `a` goes to state `x / 4`, writes `x / 2 % 2` and moves right for odd `x`, left for even `x`.
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H1_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every machine that extends one of these 22 partial tables and survives has a finite certificate. -/
def H1 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([890, 1352, 1373, 1394, 1415, 1436, 1457, 1478, 1499, 1520, 1541, 196043, 390524, 585005, 779486, 973967, 1168448, 1362929, 1557410, 1751891, 1946372, 2140853] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 30 partial tables and survives has a finite certificate, apart from the machines
that extend the table of the last list. -/
def H2 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([2335334, 2529815, 2724296, 2918777, 3113258, 1583, 1772, 12356, 21617, 30878, 40139, 49400, 58661, 67922, 77183, 86444, 4179806, 8263907, 12348008, 16432109, 20516210, 24600311, 28684412, 32768513, 36852614, 40936715, 45020816, 49104917, 53189018, 57273119] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([7177565807987] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 24 partial tables and survives has a finite certificate. -/
def H3 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([61357220, 65441321, 104966, 114227, 198899, 393380, 587861, 782342, 976823, 1171304, 5449886, 9533987, 13618088, 17702189, 21786290, 25870391, 29954492, 34038593, 38122694, 42206795, 46290896, 50374997, 54459098, 58543199] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 14 partial tables and survives has a finite certificate. -/
def H4 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([62627300, 66711401, 1560266, 1754747, 1949228, 2143709, 2338190, 2532671, 88493273, 174259394, 260025515, 345791636, 431557757, 517323878] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

lemma multi_add (P : Machine (Fin 2) (Fin 5)) (c : Cfg (Fin 2) (Fin 5)) (i j : ℕ) :
    P.multiStep c (i + j) = (P.multiStep c i).bind fun c' => P.multiStep c' j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases P.multiStep c i with
    | none => rfl
    | some c' => simp [Machine.multiStep_succ]

lemma alive_mono {P : Machine (Fin 2) (Fin 5)} {c : Cfg (Fin 2) (Fin 5)} {i j : ℕ} (hij : i ≤ j)
    (h : ∃ q T, P.multiStep c j = some ⟨some q, T⟩) : ∃ q T, P.multiStep c i = some ⟨some q, T⟩ := by
  obtain ⟨q, T, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [multi_add] at h
  cases hi : P.multiStep c i with
  | none => rw [hi] at h; cases h
  | some c' =>
    obtain ⟨u, U⟩ := c'
    cases u with
    | some u => exact ⟨u, U, rfl⟩
    | none =>
      rw [hi] at h
      cases k with
      | zero => simp at h
      | succ k =>
        have h1 : P.multiStep (⟨none, U⟩ : Cfg (Fin 2) (Fin 5)) 1 = none := rfl
        have h2 := Machine.multiStep_eq_none_mono h1 (show 1 ≤ k + 1 by omega)
        change P.multiStep _ (k + 1) = _ at h
        rw [h2] at h
        cases h

lemma alive_at {P : Machine (Fin 2) (Fin 5)} (h : ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d))) :
    ∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩ := by
  rcases h with h | h
  · exact alive_mono (by decide) h
  · exact h.1

/-- A larger table follows the run of a smaller one. -/
lemma follow {M P : Machine (Fin 2) (Fin 5)} (hsub : ∀ q a out, M q a = some out → P q a = some out)
    (j : ℕ) (s : Cfg (Fin 2) (Fin 5)) (h : M.multiStep (Machine.init []) j = some s) :
    P.multiStep (Machine.init []) j = some s := by
  induction j generalizing s with
  | zero => exact h
  | succ j ih =>
    rw [Machine.multiStep_succ] at h
    obtain ⟨⟨q, T⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [Machine.multiStep_succ, ih _ h1, Option.bind_some]
    cases q with
    | none => cases h2
    | some q =>
      change (M q T.head).map _ = _ at h2
      change (P q T.head).map _ = _
      cases hm : M q T.head with
      | none => rw [hm] at h2; cases h2
      | some out => rw [hm] at h2; rw [hsub _ _ _ hm]; exact h2

lemma digit_add (c y k i : ℕ) (h0 : c / 21 ^ k % 21 = 0) (hy : y < 21) :
    (c + y * 21 ^ k) / 21 ^ i % 21 = if i = k then y else c / 21 ^ i % 21 := by
  rcases Nat.lt_trichotomy i k with h | rfl | h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : c + y * 21 ^ (i + u + 1) = c + 21 ^ i * (21 * (y * 21 ^ u)) := by ring
    rw [if_neg (by omega), e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · rw [if_pos rfl, Nat.add_mul_div_right _ _ (by positivity)]
    omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : ∀ z, z / 21 ^ (k + u + 1) = z / 21 ^ k / 21 / 21 ^ u := by
      intro z
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      congr 1
      ring
    rw [if_neg (by omega), e, e, Nat.add_mul_div_right _ _ (by positivity)]
    congr 2
    omega

/-- Follow the table `c` to its first missing entry `(q, a)`: a machine that survives has an entry there, and by the
first-visit order its next state is at most one new. -/
lemma next_entry {P : Machine (Fin 2) (Fin 5)} {c m : ℕ} (hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))))
    (alive : ∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩)
    (order : (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩))
    (j : ℕ) (hj : j < 47176866) (q : Fin 5) (a : Fin 2)
    (hrun : (Machine.multiStep (show Machine (Fin 2) (Fin 5) from fun q a =>
        if c / 21 ^ (2 * q.val + a.val) % 21 = 0 then none else
          some (some (Fin.ofNat 5 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 4)),
            Stmt.write (Fin.ofNat 2 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 2))
              (if (c / 21 ^ (2 * q.val + a.val) % 21 - 1) % 2 = 1 then Dir.right else Dir.left)))
        (Machine.init []) j).map (fun s => (s.q, s.tape.head)) = some (some q, a))
    (hseen : ∀ i ≤ j, ∀ r ∈ (Machine.multiStep (show Machine (Fin 2) (Fin 5) from fun q a =>
        if c / 21 ^ (2 * q.val + a.val) % 21 = 0 then none else
          some (some (Fin.ofNat 5 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 4)),
            Stmt.write (Fin.ofNat 2 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 2))
              (if (c / 21 ^ (2 * q.val + a.val) % 21 - 1) % 2 = 1 then Dir.right else Dir.left)))
        (Machine.init []) i).bind Cfg.q, r.val ≤ m ∨ m = 3)
    (hfree : c / 21 ^ (2 * q.val + a.val) % 21 = 0) :
    ∃ x < 4 * (m + 2), (∀ (q' : Fin 5) (a' : Fin 2) (y : ℕ), (c + (x + 1) * 21 ^ (2 * q.val + a.val)) / 21 ^ (2 * q'.val + a'.val) % 21 = y + 1 →
      P q' a' = some (some (Fin.ofNat 5 (y / 4)),
        Stmt.write (Fin.ofNat 2 (y / 2)) (if y % 2 = 1 then Dir.right else Dir.left))) := by
  generalize hM : (show Machine (Fin 2) (Fin 5) from fun q a =>
        if c / 21 ^ (2 * q.val + a.val) % 21 = 0 then none else
          some (some (Fin.ofNat 5 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 4)),
            Stmt.write (Fin.ofNat 2 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 2))
              (if (c / 21 ^ (2 * q.val + a.val) % 21 - 1) % 2 = 1 then Dir.right else Dir.left))) = M at hrun hseen
  have hsub : ∀ q a out, M q a = some out → P q a = some out := by
    intro q a out h
    rw [← hM] at h
    change (if _ then _ else _) = _ at h
    by_cases h1 : c / 21 ^ (2 * q.val + a.val) % 21 = 0
    · rw [if_pos h1] at h
      cases h
    · rw [if_neg h1] at h
      rw [← h]
      exact hf q a (c / 21 ^ (2 * q.val + a.val) % 21 - 1) (by omega)
  obtain ⟨⟨q', T⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hrun
  obtain ⟨rfl, rfl⟩ : q' = some q ∧ T.head = a := by simpa using h2
  have hP := follow hsub j _ h1
  obtain ⟨t, U, ht⟩ := alive_mono (show j + 1 ≤ 47176866 by omega) alive
  have ht' := ht
  rw [Machine.multiStep_succ, hP, Option.bind_some] at ht'
  change (P q T.head).map _ = _ at ht'
  cases hp : P q T.head with
  | none => rw [hp] at ht'; cases ht'
  | some out =>
    obtain ⟨t', b, d⟩ := out
    rw [hp] at ht'
    obtain ⟨rfl, -⟩ : t' = some t ∧ True := by
      simp only [Option.map_some, Option.some.injEq, Cfg.mk.injEq] at ht'
      exact ⟨ht'.1, trivial⟩
    have hsmall : t.val ≤ m + 1 := by
      by_contra hbig
      have hlt : m + 1 < 5 := by omega
      obtain ⟨i, hi, V, hV⟩ := order (j + 1) (by omega) t U ht ⟨m + 1, hlt⟩ (by
        rw [Fin.lt_def]; simp only; omega)
      obtain ⟨r, W, hW⟩ := alive_mono (P := M) (show i ≤ j by omega) ⟨q, T, h1⟩
      have h3 := follow hsub i _ hW
      rw [hV] at h3
      have h4 : (⟨m + 1, hlt⟩ : Fin 5) = r := by simpa using (congrArg (Option.map Cfg.q) h3)
      have h5 := hseen i (by omega) r (by rw [hW]; rfl)
      rw [← h4] at h5
      simp only at h5
      omega
    have hb := b.isLt
    refine ⟨4 * t.val + 2 * b.val + (if d = Dir.right then 1 else 0), by split_ifs <;> omega, ?_⟩
    intro q₁ a₁ y hy
    rw [digit_add _ _ _ _ hfree (by have := t.isLt; split_ifs <;> omega)] at hy
    have ha := T.head.isLt
    have ha₁ := a₁.isLt
    by_cases hk : 2 * q₁.val + a₁.val = 2 * q.val + T.head.val
    · obtain rfl : q₁ = q := Fin.ext (by omega)
      obtain rfl : a₁ = T.head := Fin.ext (by omega)
      rw [if_pos rfl] at hy
      obtain rfl : 4 * t.val + 2 * b.val + (if d = Dir.right then 1 else 0) = y := by omega
      rw [hp]
      have key : ∀ (t : Fin 5) (b : Fin 2),
          (Fin.ofNat 5 ((4 * t.val + 2 * b.val + 0) / 4) = t ∧ Fin.ofNat 2 ((4 * t.val + 2 * b.val + 0) / 2) = b ∧
            (4 * t.val + 2 * b.val + 0) % 2 = 0) ∧
          (Fin.ofNat 5 ((4 * t.val + 2 * b.val + 1) / 4) = t ∧ Fin.ofNat 2 ((4 * t.val + 2 * b.val + 1) / 2) = b ∧
            (4 * t.val + 2 * b.val + 1) % 2 = 1) := by decide
      cases d with
      | left =>
        have hk0 := (key t b).1
        rw [if_neg (by simp : ¬ Dir.left = Dir.right), hk0.1, hk0.2.1, hk0.2.2, if_neg (by decide)]
      | right =>
        have hk0 := (key t b).2
        rw [if_pos rfl, hk0.1, hk0.2.1, hk0.2.2, if_pos rfl]
    · rw [if_neg hk] at hy
      exact hf q₁ a₁ y hy

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 P fits hfits hP alive order hx
  obtain rfl : fits = fun c => (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := funext fun c => propext (hfits c)
  have hx2 : ¬ (∃ c ∈ ([7177565807987] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([7177565807987] : List ℕ), y ∈ ([7177565807987] : List ℕ)) c hc, h⟩
  obtain ⟨c, hc, hf⟩ := hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 P _ hfits ⟨890, by decide, hf⟩ alive order
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 1) hf (alive_at alive) order 2 (by decide) 0 1 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 12, 1331 + (x + 1) * 21 ^ 1 ∈ ([1352, 1373, 1394, 1415, 1436, 1457, 1478, 1499, 1520, 1541] : List ℕ) ∨ 1331 + (x + 1) * 21 ^ 1 ∈ ([1583] : List ℕ) ∨ x = 10 := by decide
    rcases cover x hx5 with hc | hc | rfl
    · exact h1 P _ hfits ⟨_, (show ∀ y ∈ ([1352, 1373, 1394, 1415, 1436, 1457, 1478, 1499, 1520, 1541] : List ℕ), y ∈ ([890, 1352, 1373, 1394, 1415, 1436, 1457, 1478, 1499, 1520, 1541, 196043, 390524, 585005, 779486, 973967, 1168448, 1362929, 1557410, 1751891, 1946372, 2140853] : List ℕ) by decide) _ hc, hf⟩ alive order
    · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([1583] : List ℕ), y ∈ ([2335334, 2529815, 2724296, 2918777, 3113258, 1583, 1772, 12356, 21617, 30878, 40139, 49400, 58661, 67922, 77183, 86444, 4179806, 8263907, 12348008, 16432109, 20516210, 24600311, 28684412, 32768513, 36852614, 40936715, 45020816, 49104917, 53189018, 57273119] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
    · replace hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 1562 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := hf
      obtain ⟨x, hx5, hf⟩ := next_entry (m := 2) hf (alive_at alive) order 3 (by decide) 2 0 (by decide +kernel)
        (by decide +kernel) (by decide)
      have cover : ∀ x < 16, 1562 + (x + 1) * 21 ^ 4 ∈ ([196043, 390524, 585005, 779486, 973967, 1168448, 1362929, 1557410, 1751891, 1946372, 2140853] : List ℕ) ∨ 1562 + (x + 1) * 21 ^ 4 ∈ ([2335334, 2529815, 2724296, 2918777, 3113258] : List ℕ) := by decide
      rcases cover x hx5 with hc | hc
      · exact h1 P _ hfits ⟨_, (show ∀ y ∈ ([196043, 390524, 585005, 779486, 973967, 1168448, 1362929, 1557410, 1751891, 1946372, 2140853] : List ℕ), y ∈ ([890, 1352, 1373, 1394, 1415, 1436, 1457, 1478, 1499, 1520, 1541, 196043, 390524, 585005, 779486, 973967, 1168448, 1362929, 1557410, 1751891, 1946372, 2140853] : List ℕ) by decide) _ hc, hf⟩ alive order
      · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([2335334, 2529815, 2724296, 2918777, 3113258] : List ℕ), y ∈ ([2335334, 2529815, 2724296, 2918777, 3113258, 1583, 1772, 12356, 21617, 30878, 40139, 49400, 58661, 67922, 77183, 86444, 4179806, 8263907, 12348008, 16432109, 20516210, 24600311, 28684412, 32768513, 36852614, 40936715, 45020816, 49104917, 53189018, 57273119] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨1772, by decide, hf⟩ alive order hx2
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 1) hf (alive_at alive) order 2 (by decide) 1 1 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 12, 3095 + (x + 1) * 21 ^ 3 ∈ ([12356, 21617, 30878, 40139, 49400, 58661, 67922, 77183, 86444] : List ℕ) ∨ 3095 + (x + 1) * 21 ^ 3 ∈ ([104966, 114227] : List ℕ) ∨ x = 9 := by decide
    rcases cover x hx5 with hc | hc | rfl
    · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([12356, 21617, 30878, 40139, 49400, 58661, 67922, 77183, 86444] : List ℕ), y ∈ ([2335334, 2529815, 2724296, 2918777, 3113258, 1583, 1772, 12356, 21617, 30878, 40139, 49400, 58661, 67922, 77183, 86444, 4179806, 8263907, 12348008, 16432109, 20516210, 24600311, 28684412, 32768513, 36852614, 40936715, 45020816, 49104917, 53189018, 57273119] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
    · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([104966, 114227] : List ℕ), y ∈ ([61357220, 65441321, 104966, 114227, 198899, 393380, 587861, 782342, 976823, 1171304, 5449886, 9533987, 13618088, 17702189, 21786290, 25870391, 29954492, 34038593, 38122694, 42206795, 46290896, 50374997, 54459098, 58543199] : List ℕ) by decide) _ hc, hf⟩ alive order
    · replace hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 95705 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := hf
      obtain ⟨x, hx5, hf⟩ := next_entry (m := 2) hf (alive_at alive) order 3 (by decide) 2 1 (by decide +kernel)
        (by decide +kernel) (by decide)
      have cover : ∀ x < 16, 95705 + (x + 1) * 21 ^ 5 ∈ ([4179806, 8263907, 12348008, 16432109, 20516210, 24600311, 28684412, 32768513, 36852614, 40936715, 45020816, 49104917, 53189018, 57273119] : List ℕ) ∨ 95705 + (x + 1) * 21 ^ 5 ∈ ([61357220, 65441321] : List ℕ) := by decide
      rcases cover x hx5 with hc | hc
      · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([4179806, 8263907, 12348008, 16432109, 20516210, 24600311, 28684412, 32768513, 36852614, 40936715, 45020816, 49104917, 53189018, 57273119] : List ℕ), y ∈ ([2335334, 2529815, 2724296, 2918777, 3113258, 1583, 1772, 12356, 21617, 30878, 40139, 49400, 58661, 67922, 77183, 86444, 4179806, 8263907, 12348008, 16432109, 20516210, 24600311, 28684412, 32768513, 36852614, 40936715, 45020816, 49104917, 53189018, 57273119] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
      · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([61357220, 65441321] : List ℕ), y ∈ ([61357220, 65441321, 104966, 114227, 198899, 393380, 587861, 782342, 976823, 1171304, 5449886, 9533987, 13618088, 17702189, 21786290, 25870391, 29954492, 34038593, 38122694, 42206795, 46290896, 50374997, 54459098, 58543199] : List ℕ) by decide) _ hc, hf⟩ alive order
  · exact h3 P _ hfits ⟨198899, by decide, hf⟩ alive order
  · exact h3 P _ hfits ⟨393380, by decide, hf⟩ alive order
  · exact h3 P _ hfits ⟨587861, by decide, hf⟩ alive order
  · exact h3 P _ hfits ⟨782342, by decide, hf⟩ alive order
  · exact h3 P _ hfits ⟨976823, by decide, hf⟩ alive order
  · exact h3 P _ hfits ⟨1171304, by decide, hf⟩ alive order
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 2) hf (alive_at alive) order 4 (by decide) 2 1 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 16, 1365785 + (x + 1) * 21 ^ 5 ∈ ([5449886, 9533987, 13618088, 17702189, 21786290, 25870391, 29954492, 34038593, 38122694, 42206795, 46290896, 50374997, 54459098, 58543199] : List ℕ) ∨ 1365785 + (x + 1) * 21 ^ 5 ∈ ([62627300, 66711401] : List ℕ) := by decide
    rcases cover x hx5 with hc | hc
    · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([5449886, 9533987, 13618088, 17702189, 21786290, 25870391, 29954492, 34038593, 38122694, 42206795, 46290896, 50374997, 54459098, 58543199] : List ℕ), y ∈ ([61357220, 65441321, 104966, 114227, 198899, 393380, 587861, 782342, 976823, 1171304, 5449886, 9533987, 13618088, 17702189, 21786290, 25870391, 29954492, 34038593, 38122694, 42206795, 46290896, 50374997, 54459098, 58543199] : List ℕ) by decide) _ hc, hf⟩ alive order
    · exact h4 P _ hfits ⟨_, (show ∀ y ∈ ([62627300, 66711401] : List ℕ), y ∈ ([62627300, 66711401, 1560266, 1754747, 1949228, 2143709, 2338190, 2532671, 88493273, 174259394, 260025515, 345791636, 431557757, 517323878] : List ℕ) by decide) _ hc, hf⟩ alive order
  · exact h4 P _ hfits ⟨1560266, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨1754747, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨1949228, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨2143709, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨2338190, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨2532671, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨88493273, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨174259394, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨260025515, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨345791636, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨431557757, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨517323878, by decide, hf⟩ alive order

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H1_R1
