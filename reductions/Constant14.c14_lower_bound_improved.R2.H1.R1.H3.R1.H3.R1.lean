import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1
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

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every machine that extends one of these 23 partial tables and survives has a finite certificate, apart from the machines
that extend the table of the last list. -/
def H1 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([890, 1331, 1772, 3095, 198899, 393380, 587861, 782342, 976823, 1171304, 1365785, 1560266, 1754747, 1949228, 2143709, 2338190, 2532671, 88493273, 174259394, 260025515, 345791636, 431557757, 517323878] : List ℕ), fits c) →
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

/-- Every machine that extends one of these 41 partial tables and survives has a finite certificate, apart from the machines
that extend one of the 10 tables of the last list. -/
def H2 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 2921633, 3116114, 199781, 394262, 588743, 783224, 977705, 1172186, 1366667, 1561148, 1755629, 1950110, 2144591, 2339072, 1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([419531751647, 909385242494, 3292225382237, 7309077538274, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 31 partial tables and survives has a finite certificate, apart from the machines
that extend one of the 3 tables of the last list. -/
def H3 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373, 2728034, 1804011056, 3605099597, 5406188138, 7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253, 828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([7414937242490, 8118191086496, 10360215118982] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 17 partial tables and survives has a finite certificate, apart from the machines
that extend the table of the last list. -/
def H4 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([4799903884280, 5594183930861, 6388463977442, 7182744024023, 7977024070604, 8771304117185, 9565584163766, 10359864210347, 11154144256928, 11948424303509, 12742704350090, 13536984396671, 14331264443252, 15125544489833, 15919824536414, 36024693335, 3116996] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([2395152811598] : List ℕ), fits c) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 P fits hfits hP alive order hx
  obtain rfl : fits = fun c => (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := funext fun c => propext (hfits c)
  have hx1 : ¬ (∃ c ∈ ([7177565807987] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([7177565807987] : List ℕ), y ∈ ([419531751647, 909385242494, 2395152811598, 3292225382237, 7177565807987, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ)) c hc, h⟩
  have hx2 : ¬ (∃ c ∈ ([419531751647, 909385242494, 3292225382237, 7309077538274, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([419531751647, 909385242494, 3292225382237, 7309077538274, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ), y ∈ ([419531751647, 909385242494, 2395152811598, 3292225382237, 7177565807987, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ)) c hc, h⟩
  have hx3 : ¬ (∃ c ∈ ([7414937242490, 8118191086496, 10360215118982] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([7414937242490, 8118191086496, 10360215118982] : List ℕ), y ∈ ([419531751647, 909385242494, 2395152811598, 3292225382237, 7177565807987, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ)) c hc, h⟩
  have hx4 : ¬ (∃ c ∈ ([2395152811598] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([2395152811598] : List ℕ), y ∈ ([419531751647, 909385242494, 2395152811598, 3292225382237, 7177565807987, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ)) c hc, h⟩
  obtain ⟨c, hc, hf⟩ := hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 P _ hfits ⟨890, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1331, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1772, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨3095, by decide, hf⟩ alive order hx1
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 2) hf (alive_at alive) order 2 (by decide) 2 0 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 16, 4418 + (x + 1) * 21 ^ 4 ∈ ([198899, 393380, 587861, 782342, 976823, 1171304, 1365785, 1560266, 1754747, 1949228, 2143709, 2338190, 2532671] : List ℕ) ∨ 4418 + (x + 1) * 21 ^ 4 ∈ ([2921633, 3116114] : List ℕ) ∨ x = 13 := by decide
    rcases cover x hx5 with hc | hc | rfl
    · exact h1 P _ hfits ⟨_, (show ∀ y ∈ ([198899, 393380, 587861, 782342, 976823, 1171304, 1365785, 1560266, 1754747, 1949228, 2143709, 2338190, 2532671] : List ℕ), y ∈ ([890, 1331, 1772, 3095, 198899, 393380, 587861, 782342, 976823, 1171304, 1365785, 1560266, 1754747, 1949228, 2143709, 2338190, 2532671, 88493273, 174259394, 260025515, 345791636, 431557757, 517323878] : List ℕ) by decide) _ hc, hf⟩ alive order hx1
    · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([2921633, 3116114] : List ℕ), y ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 2921633, 3116114, 199781, 394262, 588743, 783224, 977705, 1172186, 1366667, 1561148, 1755629, 1950110, 2144591, 2339072, 1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
    · replace hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 2727152 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := hf
      obtain ⟨x, hx5, hf⟩ := next_entry (m := 3) hf (alive_at alive) order 3 (by decide) 3 0 (by decide +kernel)
        (by decide +kernel) (by decide)
      have cover : ∀ x < 20, 2727152 + (x + 1) * 21 ^ 6 ∈ ([88493273, 174259394, 260025515, 345791636, 431557757, 517323878] : List ℕ) ∨ 2727152 + (x + 1) * 21 ^ 6 ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572] : List ℕ) := by decide
      rcases cover x hx5 with hc | hc
      · exact h1 P _ hfits ⟨_, (show ∀ y ∈ ([88493273, 174259394, 260025515, 345791636, 431557757, 517323878] : List ℕ), y ∈ ([890, 1331, 1772, 3095, 198899, 393380, 587861, 782342, 976823, 1171304, 1365785, 1560266, 1754747, 1949228, 2143709, 2338190, 2532671, 88493273, 174259394, 260025515, 345791636, 431557757, 517323878] : List ℕ) by decide) _ hc, hf⟩ alive order hx1
      · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572] : List ℕ), y ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 2921633, 3116114, 199781, 394262, 588743, 783224, 977705, 1172186, 1366667, 1561148, 1755629, 1950110, 2144591, 2339072, 1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 2) hf (alive_at alive) order 2 (by decide) 2 0 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 16, 5300 + (x + 1) * 21 ^ 4 ∈ ([199781, 394262, 588743, 783224, 977705, 1172186, 1366667, 1561148, 1755629, 1950110, 2144591, 2339072] : List ℕ) ∨ 5300 + (x + 1) * 21 ^ 4 ∈ ([2728034] : List ℕ) ∨ 5300 + (x + 1) * 21 ^ 4 ∈ ([3116996] : List ℕ) ∨ x = 12 ∨ x = 14 := by decide
    rcases cover x hx5 with hc | hc | hc | rfl | rfl
    · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([199781, 394262, 588743, 783224, 977705, 1172186, 1366667, 1561148, 1755629, 1950110, 2144591, 2339072] : List ℕ), y ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 2921633, 3116114, 199781, 394262, 588743, 783224, 977705, 1172186, 1366667, 1561148, 1755629, 1950110, 2144591, 2339072, 1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
    · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([2728034] : List ℕ), y ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373, 2728034, 1804011056, 3605099597, 5406188138, 7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253, 828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ) by decide) _ hc, hf⟩ alive order hx3
    · exact h4 P _ hfits ⟨_, (show ∀ y ∈ ([3116996] : List ℕ), y ∈ ([4799903884280, 5594183930861, 6388463977442, 7182744024023, 7977024070604, 8771304117185, 9565584163766, 10359864210347, 11154144256928, 11948424303509, 12742704350090, 13536984396671, 14331264443252, 15125544489833, 15919824536414, 36024693335, 3116996] : List ℕ) by decide) _ hc, hf⟩ alive order hx4
    · replace hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 2533553 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := hf
      obtain ⟨x, hx5, hf⟩ := next_entry (m := 3) hf (alive_at alive) order 3 (by decide) 3 1 (by decide +kernel)
        (by decide +kernel) (by decide)
      have cover : ∀ x < 20, 2533553 + (x + 1) * 21 ^ 7 ∈ ([1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ) ∨ 2533553 + (x + 1) * 21 ^ 7 ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373] : List ℕ) := by decide
      rcases cover x hx5 with hc | hc
      · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ), y ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 2921633, 3116114, 199781, 394262, 588743, 783224, 977705, 1172186, 1366667, 1561148, 1755629, 1950110, 2144591, 2339072, 1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
      · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373] : List ℕ), y ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373, 2728034, 1804011056, 3605099597, 5406188138, 7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253, 828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ) by decide) _ hc, hf⟩ alive order hx3
    · replace hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 2922515 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := hf
      obtain ⟨x, hx5, hf⟩ := next_entry (m := 3) hf (alive_at alive) order 3 (by decide) 3 1 (by decide +kernel)
        (by decide +kernel) (by decide)
      have cover : ∀ x < 20, 2922515 + (x + 1) * 21 ^ 7 ∈ ([1804011056, 3605099597, 5406188138, 7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253] : List ℕ) ∨ 2922515 + (x + 1) * 21 ^ 7 ∈ ([36024693335] : List ℕ) ∨ x = 18 := by decide
      rcases cover x hx5 with hc | hc | rfl
      · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([1804011056, 3605099597, 5406188138, 7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253] : List ℕ), y ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373, 2728034, 1804011056, 3605099597, 5406188138, 7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253, 828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ) by decide) _ hc, hf⟩ alive order hx3
      · exact h4 P _ hfits ⟨_, (show ∀ y ∈ ([36024693335] : List ℕ), y ∈ ([4799903884280, 5594183930861, 6388463977442, 7182744024023, 7977024070604, 8771304117185, 9565584163766, 10359864210347, 11154144256928, 11948424303509, 12742704350090, 13536984396671, 14331264443252, 15125544489833, 15919824536414, 36024693335, 3116996] : List ℕ) by decide) _ hc, hf⟩ alive order hx4
      · replace hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 34223604794 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := hf
        obtain ⟨x, hx5, hf⟩ := next_entry (m := 3) hf (alive_at alive) order 4 (by decide) 4 1 (by decide +kernel)
          (by decide +kernel) (by decide)
        have cover : ∀ x < 20, 34223604794 + (x + 1) * 21 ^ 9 ∈ ([828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ) ∨ 34223604794 + (x + 1) * 21 ^ 9 ∈ ([4799903884280, 5594183930861, 6388463977442, 7182744024023, 7977024070604, 8771304117185, 9565584163766, 10359864210347, 11154144256928, 11948424303509, 12742704350090, 13536984396671, 14331264443252, 15125544489833, 15919824536414] : List ℕ) := by decide
        rcases cover x hx5 with hc | hc
        · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ), y ∈ ([25217773127, 27018861668, 28819950209, 30621038750, 32422127291, 34223215832, 36024304373, 2728034, 1804011056, 3605099597, 5406188138, 7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253, 828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ) by decide) _ hc, hf⟩ alive order hx3
        · exact h4 P _ hfits ⟨_, (show ∀ y ∈ ([4799903884280, 5594183930861, 6388463977442, 7182744024023, 7977024070604, 8771304117185, 9565584163766, 10359864210347, 11154144256928, 11948424303509, 12742704350090, 13536984396671, 14331264443252, 15125544489833, 15919824536414] : List ℕ), y ∈ ([4799903884280, 5594183930861, 6388463977442, 7182744024023, 7977024070604, 8771304117185, 9565584163766, 10359864210347, 11154144256928, 11948424303509, 12742704350090, 13536984396671, 14331264443252, 15125544489833, 15919824536414, 36024693335, 3116996] : List ℕ) by decide) _ hc, hf⟩ alive order hx4

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1
