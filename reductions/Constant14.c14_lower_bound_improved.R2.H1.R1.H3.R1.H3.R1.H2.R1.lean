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

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H2_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every machine that extends one of these 39 partial tables and survives has a finite certificate, apart from the machines
that extend one of the 3 tables of the last list. -/
def H1 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 88687754, 174453875, 260219996, 345986117, 431752238, 517518359, 603284480, 689050601, 774816722, 860582843, 946348964, 1032115085, 1117881206, 1203647327, 1289413448, 1375179569, 1460945690, 1546711811, 795912524513, 1590192571094, 2384472617675, 3178752664256, 3973032710837, 4767312757418, 5561592803999] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([909385242494, 3292225382237, 7309077538274] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 30 partial tables and survives has a finite certificate, apart from the machines
that extend one of the 6 tables of the last list. -/
def H2 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([6355872850580, 7150152897161, 7944432943742, 8738712990323, 9532993036904, 10327273083485, 11121553130066, 11915833176647, 12710113223228, 13504393269809, 14298673316390, 15092953362971, 15887233409552, 1718244053, 3116114, 199802, 199823, 199844, 199865, 199886, 199907, 199928, 199949, 199970, 199991, 200012, 200033, 200054, 200075, 200096] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 19 partial tables and survives has a finite certificate, apart from the machines
that extend the table of the last list. -/
def H3 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([200117, 394262, 588743, 783224, 977705, 1172186, 1375928, 1385189, 1394450, 1403711, 1412972, 1422233, 1431494, 1440755, 1450016, 1459277, 1468538, 1477799, 1487060] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([419531751647] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that extends one of these 21 partial tables and survives has a finite certificate. -/
def H4 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([1496321, 1505582, 1514843, 1561148, 1755629, 1950110, 2144591, 2339072, 1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ), fits c) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 P fits hfits hP alive order hx
  obtain rfl : fits = fun c => (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := funext fun c => propext (hfits c)
  have hx1 : ¬ (∃ c ∈ ([909385242494, 3292225382237, 7309077538274] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([909385242494, 3292225382237, 7309077538274] : List ℕ), y ∈ ([419531751647, 909385242494, 3292225382237, 7309077538274, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ)) c hc, h⟩
  have hx2 : ¬ (∃ c ∈ ([13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ), y ∈ ([419531751647, 909385242494, 3292225382237, 7309077538274, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ)) c hc, h⟩
  have hx3 : ¬ (∃ c ∈ ([419531751647] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    rintro ⟨c, hc, h⟩
    exact hx ⟨c, (by decide : ∀ y ∈ ([419531751647] : List ℕ), y ∈ ([419531751647, 909385242494, 3292225382237, 7309077538274, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ)) c hc, h⟩
  obtain ⟨c, hc, hf⟩ := hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 P _ hfits ⟨603089999, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨688856120, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨774622241, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨860388362, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨946154483, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1031920604, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1117686725, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1203452846, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1289218967, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1374985088, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1460751209, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1546517330, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1632283451, by decide, hf⟩ alive order hx1
  · exact h1 P _ hfits ⟨1718049572, by decide, hf⟩ alive order hx1
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 3) hf (alive_at alive) order 3 (by decide) 3 0 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 20, 2921633 + (x + 1) * 21 ^ 6 ∈ ([88687754, 174453875, 260219996, 345986117, 431752238, 517518359, 603284480, 689050601, 774816722, 860582843, 946348964, 1032115085, 1117881206, 1203647327, 1289413448, 1375179569, 1460945690, 1546711811] : List ℕ) ∨ 2921633 + (x + 1) * 21 ^ 6 ∈ ([1718244053] : List ℕ) ∨ x = 18 := by decide
    rcases cover x hx5 with hc | hc | rfl
    · exact h1 P _ hfits ⟨_, (show ∀ y ∈ ([88687754, 174453875, 260219996, 345986117, 431752238, 517518359, 603284480, 689050601, 774816722, 860582843, 946348964, 1032115085, 1117881206, 1203647327, 1289413448, 1375179569, 1460945690, 1546711811] : List ℕ), y ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 88687754, 174453875, 260219996, 345986117, 431752238, 517518359, 603284480, 689050601, 774816722, 860582843, 946348964, 1032115085, 1117881206, 1203647327, 1289413448, 1375179569, 1460945690, 1546711811, 795912524513, 1590192571094, 2384472617675, 3178752664256, 3973032710837, 4767312757418, 5561592803999] : List ℕ) by decide) _ hc, hf⟩ alive order hx1
    · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([1718244053] : List ℕ), y ∈ ([6355872850580, 7150152897161, 7944432943742, 8738712990323, 9532993036904, 10327273083485, 11121553130066, 11915833176647, 12710113223228, 13504393269809, 14298673316390, 15092953362971, 15887233409552, 1718244053, 3116114, 199802, 199823, 199844, 199865, 199886, 199907, 199928, 199949, 199970, 199991, 200012, 200033, 200054, 200075, 200096] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
    · replace hf : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 1632477932 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := hf
      obtain ⟨x, hx5, hf⟩ := next_entry (m := 3) hf (alive_at alive) order 4 (by decide) 4 1 (by decide +kernel)
        (by decide +kernel) (by decide)
      have cover : ∀ x < 20, 1632477932 + (x + 1) * 21 ^ 9 ∈ ([795912524513, 1590192571094, 2384472617675, 3178752664256, 3973032710837, 4767312757418, 5561592803999] : List ℕ) ∨ 1632477932 + (x + 1) * 21 ^ 9 ∈ ([6355872850580, 7150152897161, 7944432943742, 8738712990323, 9532993036904, 10327273083485, 11121553130066, 11915833176647, 12710113223228, 13504393269809, 14298673316390, 15092953362971, 15887233409552] : List ℕ) := by decide
      rcases cover x hx5 with hc | hc
      · exact h1 P _ hfits ⟨_, (show ∀ y ∈ ([795912524513, 1590192571094, 2384472617675, 3178752664256, 3973032710837, 4767312757418, 5561592803999] : List ℕ), y ∈ ([603089999, 688856120, 774622241, 860388362, 946154483, 1031920604, 1117686725, 1203452846, 1289218967, 1374985088, 1460751209, 1546517330, 1632283451, 1718049572, 88687754, 174453875, 260219996, 345986117, 431752238, 517518359, 603284480, 689050601, 774816722, 860582843, 946348964, 1032115085, 1117881206, 1203647327, 1289413448, 1375179569, 1460945690, 1546711811, 795912524513, 1590192571094, 2384472617675, 3178752664256, 3973032710837, 4767312757418, 5561592803999] : List ℕ) by decide) _ hc, hf⟩ alive order hx1
      · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([6355872850580, 7150152897161, 7944432943742, 8738712990323, 9532993036904, 10327273083485, 11121553130066, 11915833176647, 12710113223228, 13504393269809, 14298673316390, 15092953362971, 15887233409552] : List ℕ), y ∈ ([6355872850580, 7150152897161, 7944432943742, 8738712990323, 9532993036904, 10327273083485, 11121553130066, 11915833176647, 12710113223228, 13504393269809, 14298673316390, 15092953362971, 15887233409552, 1718244053, 3116114, 199802, 199823, 199844, 199865, 199886, 199907, 199928, 199949, 199970, 199991, 200012, 200033, 200054, 200075, 200096] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
  · exact h2 P _ hfits ⟨3116114, by decide, hf⟩ alive order hx2
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 2) hf (alive_at alive) order 3 (by decide) 0 1 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 16, 199781 + (x + 1) * 21 ^ 1 ∈ ([199802, 199823, 199844, 199865, 199886, 199907, 199928, 199949, 199970, 199991, 200012, 200033, 200054, 200075, 200096] : List ℕ) ∨ 199781 + (x + 1) * 21 ^ 1 ∈ ([200117] : List ℕ) := by decide
    rcases cover x hx5 with hc | hc
    · exact h2 P _ hfits ⟨_, (show ∀ y ∈ ([199802, 199823, 199844, 199865, 199886, 199907, 199928, 199949, 199970, 199991, 200012, 200033, 200054, 200075, 200096] : List ℕ), y ∈ ([6355872850580, 7150152897161, 7944432943742, 8738712990323, 9532993036904, 10327273083485, 11121553130066, 11915833176647, 12710113223228, 13504393269809, 14298673316390, 15092953362971, 15887233409552, 1718244053, 3116114, 199802, 199823, 199844, 199865, 199886, 199907, 199928, 199949, 199970, 199991, 200012, 200033, 200054, 200075, 200096] : List ℕ) by decide) _ hc, hf⟩ alive order hx2
    · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([200117] : List ℕ), y ∈ ([200117, 394262, 588743, 783224, 977705, 1172186, 1375928, 1385189, 1394450, 1403711, 1412972, 1422233, 1431494, 1440755, 1450016, 1459277, 1468538, 1477799, 1487060] : List ℕ) by decide) _ hc, hf⟩ alive order hx3
  · exact h3 P _ hfits ⟨394262, by decide, hf⟩ alive order hx3
  · exact h3 P _ hfits ⟨588743, by decide, hf⟩ alive order hx3
  · exact h3 P _ hfits ⟨783224, by decide, hf⟩ alive order hx3
  · exact h3 P _ hfits ⟨977705, by decide, hf⟩ alive order hx3
  · exact h3 P _ hfits ⟨1172186, by decide, hf⟩ alive order hx3
  · obtain ⟨x, hx5, hf⟩ := next_entry (m := 2) hf (alive_at alive) order 3 (by decide) 1 1 (by decide +kernel)
      (by decide +kernel) (by decide)
    have cover : ∀ x < 16, 1366667 + (x + 1) * 21 ^ 3 ∈ ([1375928, 1385189, 1394450, 1403711, 1412972, 1422233, 1431494, 1440755, 1450016, 1459277, 1468538, 1477799, 1487060] : List ℕ) ∨ 1366667 + (x + 1) * 21 ^ 3 ∈ ([1496321, 1505582, 1514843] : List ℕ) := by decide
    rcases cover x hx5 with hc | hc
    · exact h3 P _ hfits ⟨_, (show ∀ y ∈ ([1375928, 1385189, 1394450, 1403711, 1412972, 1422233, 1431494, 1440755, 1450016, 1459277, 1468538, 1477799, 1487060] : List ℕ), y ∈ ([200117, 394262, 588743, 783224, 977705, 1172186, 1375928, 1385189, 1394450, 1403711, 1412972, 1422233, 1431494, 1440755, 1450016, 1459277, 1468538, 1477799, 1487060] : List ℕ) by decide) _ hc, hf⟩ alive order hx3
    · exact h4 P _ hfits ⟨_, (show ∀ y ∈ ([1496321, 1505582, 1514843] : List ℕ), y ∈ ([1496321, 1505582, 1514843, 1561148, 1755629, 1950110, 2144591, 2339072, 1803622094, 3604710635, 5405799176, 7206887717, 9007976258, 10809064799, 12610153340, 14411241881, 16212330422, 18013418963, 19814507504, 21615596045, 23416684586] : List ℕ) by decide) _ hc, hf⟩ alive order
  · exact h4 P _ hfits ⟨1561148, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨1755629, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨1950110, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨2144591, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨2339072, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨1803622094, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨3604710635, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨5405799176, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨7206887717, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨9007976258, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨10809064799, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨12610153340, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨14411241881, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨16212330422, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨18013418963, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨19814507504, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨21615596045, by decide, hf⟩ alive order
  · exact h4 P _ hfits ⟨23416684586, by decide, hf⟩ alive order

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H2_R1
