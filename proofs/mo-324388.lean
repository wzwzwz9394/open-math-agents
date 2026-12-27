import OMAStatements.S_mo_324388

open OMA.S_mo_324388

namespace OMA.P_mo_324388

private abbrev Coord := Fin 3 × Bool
private abbrev SymPt := Coord × Coord × Coord

private def negS (k : Fin 3) : Fin 3 := ⟨2 - k.1, by omega⟩
private def negC (s : Fin 3 → Fin 3) (c : Coord) : Coord :=
  (c.1, if s c.1 == 1 then false else !c.2)
private def symPos (s : Fin 3 → Fin 3) (c : Coord) : Bool :=
  (if c.2 then negS (s c.1) else s c.1) == 2

private def symTurnX (s : Fin 3 → Fin 3) (p : SymPt) : SymPt :=
  if symPos s p.1 then (p.1, negC s p.2.2, p.2.1) else p

private def symTurnZ (s : Fin 3 → Fin 3) (p : SymPt) : SymPt :=
  if symPos s p.2.2 then (negC s p.2.1, p.1, p.2.2) else p

private def symStep (s : Fin 3 → Fin 3) (p : SymPt) : SymPt := symTurnZ s (symTurnX s p)

private def evalC (v : Fin 3 → ℝ) (c : Coord) : ℝ := if c.2 then -v c.1 else v c.1
private def evalP (v : Fin 3 → ℝ) (p : SymPt) : Point ℝ :=
  (evalC v p.1, evalC v p.2.1, evalC v p.2.2)

private def init : SymPt := ((0, false), (1, false), (2, false))

private lemma evalC_neg (v : Fin 3 → ℝ) (s : Fin 3 → Fin 3)
    (hs : ∀ i, (0 < v i ↔ s i = 2) ∧ (v i < 0 ↔ s i = 0)) (c : Coord) :
    evalC v (negC s c) = -evalC v c := by
  rcases c with ⟨i, _ | _⟩ <;> dsimp [evalC, negC] <;> by_cases h : s i = 1
  · have h0 : v i = 0 := by
      have hp : ¬ 0 < v i := fun hh => by have := (hs i).1.mp hh; omega
      have hn : ¬ v i < 0 := fun hh => by have := (hs i).2.mp hh; omega
      linarith
    simp [h, h0]
  · simp [h]
  · have h0 : v i = 0 := by
      have hp : ¬ 0 < v i := fun hh => by have := (hs i).1.mp hh; omega
      have hn : ¬ v i < 0 := fun hh => by have := (hs i).2.mp hh; omega
      linarith
    simp [h, h0]
  · simp [h]

private lemma evalC_pos (v : Fin 3 → ℝ) (s : Fin 3 → Fin 3)
    (hs : ∀ i, (0 < v i ↔ s i = 2) ∧ (v i < 0 ↔ s i = 0)) (c : Coord) :
    0 < evalC v c ↔ symPos s c = true := by
  rcases c with ⟨i, _ | _⟩
  · simpa [evalC, symPos] using (hs i).1
  · have h := (hs i).2
    have hneg : 0 < -v i ↔ v i < 0 := by constructor <;> intro hh <;> linarith
    have hsneg : (negS (s i) == 2) = true ↔ s i = 0 := by
      have : s i = 0 ∨ s i = 1 ∨ s i = 2 := by omega
      rcases this with hs' | hs' | hs' <;> simp [negS, hs']
    simpa [evalC, symPos, hneg, hsneg] using h

private lemma evalP_step (v : Fin 3 → ℝ) (s : Fin 3 → Fin 3)
    (hs : ∀ i, (0 < v i ↔ s i = 2) ∧ (v i < 0 ↔ s i = 0)) (p : SymPt) :
    evalP v (symStep s p) = step (evalP v p) := by
  have h1 := evalC_pos v s hs
  have hx (q : SymPt) : evalP v (symTurnX s q) = turnX (evalP v q) := by
    unfold symTurnX turnX
    by_cases h : symPos s q.1 = true
    · have h' : 0 < (evalP v q).1 := (h1 q.1).mpr h
      rw [if_pos h, if_pos h']; simp only [evalP, evalC_neg v s hs]
    · have h' : ¬ 0 < (evalP v q).1 := fun hh => h ((h1 q.1).mp hh)
      rw [if_neg h, if_neg h']
  have hz (q : SymPt) : evalP v (symTurnZ s q) = turnZ (evalP v q) := by
    unfold symTurnZ turnZ
    by_cases h : symPos s q.2.2 = true
    · have h' : 0 < (evalP v q).2.2 := (h1 q.2.2).mpr h
      rw [if_pos h, if_pos h']; simp only [evalP, evalC_neg v s hs]
    · have h' : ¬ 0 < (evalP v q).2.2 := fun hh => h ((h1 q.2.2).mp hh)
      rw [if_neg h, if_neg h']
  simp only [symStep, step, Function.comp_apply, hz, hx]

private lemma iter_mul {α : Type} (f : α → α) (x : α) (n m : ℕ)
    (h : (f^[n]) x = x) : (f^[n * m]) x = x := by
  rw [Function.iterate_mul]; exact Function.iterate_fixed h m

private def iterN {α : Type} : ℕ → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => iterN n f (f x)

private lemma iterN_eq {α : Type} (n : ℕ) (f : α → α) (x : α) :
    iterN n f x = (f^[n]) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (ih (f x)).trans (Function.iterate_succ_apply f n x).symm

private def mkS (a b c : Fin 3) : Fin 3 → Fin 3
  | 0 => a | 1 => b | 2 => c

private def eqC (s : Fin 3 → Fin 3) (c d : Coord) : Bool :=
  (s c.1 == 1 && s d.1 == 1) || (c == d)

private def eqP (s : Fin 3 → Fin 3) (p q : SymPt) : Bool :=
  eqC s p.1 q.1 && eqC s p.2.1 q.2.1 && eqC s p.2.2 q.2.2

private lemma val_zero_of_s_one {v : Fin 3 → ℝ} {s : Fin 3 → Fin 3}
    (hs : ∀ i, (0 < v i ↔ s i = 2) ∧ (v i < 0 ↔ s i = 0)) {i : Fin 3} (h : s i = 1) :
    v i = 0 := by
  have hp : ¬ 0 < v i := fun hh => by have := (hs i).1.mp hh; omega
  have hn : ¬ v i < 0 := fun hh => by have := (hs i).2.mp hh; omega
  linarith

private lemma evalP_eq_of_eqP {v : Fin 3 → ℝ} {s : Fin 3 → Fin 3}
    (hs : ∀ i, (0 < v i ↔ s i = 2) ∧ (v i < 0 ↔ s i = 0)) {p q : SymPt}
    (h : eqP s p q = true) : evalP v p = evalP v q := by
  have ec {c d : Coord} (hcd : eqC s c d = true) : evalC v c = evalC v d := by
    simp only [eqC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcd
    rcases hcd with ⟨hc, hd⟩ | rfl
    · simp [evalC, val_zero_of_s_one hs hc, val_zero_of_s_one hs hd]
    · rfl
  simp only [eqP, Bool.and_eq_true] at h
  exact Prod.ext (ec h.1.1) (Prod.ext (ec h.1.2) (ec h.2))

private lemma sym_all (a b c : Fin 3) :
    eqP (mkS a b c) (((symStep (mkS a b c))^[15]) init) init = true ∨
    eqP (mkS a b c) (((symStep (mkS a b c))^[7]) init) init = true := by
  rw [← iterN_eq, ← iterN_eq]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

private lemma sym15 (a b c : Fin 3) (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) :
    ((symStep (mkS a b c))^[15]) init = init := by
  rw [← iterN_eq]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | contradiction | decide +kernel

private lemma periods (x y z : ℝ) :
    (step^[105]) (x, y, z) = (x, y, z) ∧
    (x ≠ 0 → y ≠ 0 → z ≠ 0 → (step^[15]) (x, y, z) = (x, y, z)) := by
  let v : Fin 3 → ℝ := ![x, y, z]
  let sg (r : ℝ) : Fin 3 := if 0 < r then 2 else if r < 0 then 0 else 1
  let s : Fin 3 → Fin 3 := mkS (sg x) (sg y) (sg z)
  have hs : ∀ i, (0 < v i ↔ s i = 2) ∧ (v i < 0 ↔ s i = 0) := by
    intro i
    fin_cases i <;> dsimp [v, s, mkS, sg] <;> split_ifs <;>
      exact ⟨by constructor <;> intro h <;> first | rfl | omega | linarith,
             by constructor <;> intro h <;> first | rfl | omega | linarith⟩
  have hsc : Function.Semiconj (evalP v) (symStep s) step := evalP_step v s hs
  have h0 : evalP v init = (x, y, z) := rfl
  constructor
  · rcases sym_all (sg x) (sg y) (sg z) with h | h
    · exact iter_mul step (x, y, z) 15 7
        (by rw [← h0, ← hsc.iterate_right 15 init]; exact evalP_eq_of_eqP hs h)
    · exact iter_mul step (x, y, z) 7 15
        (by rw [← h0, ← hsc.iterate_right 7 init]; exact evalP_eq_of_eqP hs h)
  · intro hx hy hz
    have hne (r : ℝ) (hr : r ≠ 0) : sg r ≠ 1 := by
      dsimp [sg]; split_ifs <;> first | decide | exact absurd (le_antisymm (not_lt.mp ‹_›) (not_lt.mp ‹_›)) hr
    rw [← h0, ← hsc.iterate_right 15 init, sym15 _ _ _ (hne x hx) (hne y hy) (hne z hz)]

private lemma bij_four (f : Point ℝ → Point ℝ) (hm : Set.MapsTo f sphere sphere)
    (hf : ∀ p, f (f (f (f p))) = p) : Set.BijOn f sphere sphere := by
  refine ⟨hm, fun a _ b _ h => ?_, fun b hb => ⟨f (f (f b)), hm (hm (hm hb)), hf b⟩⟩
  have hh := congrArg (fun p => f (f (f p))) h
  simpa only [hf] using hh

end OMA.P_mo_324388

theorem OMA.solution : type_of% @OMA.S_mo_324388.main := by
  refine ⟨OMA.P_mo_324388.bij_four turnX ?_ ?_, OMA.P_mo_324388.bij_four turnZ ?_ ?_,
    ?_, fun ⟨x, y, z⟩ _ => (OMA.P_mo_324388.periods x y z).1,
    fun ⟨x, y, z⟩ _ => (OMA.P_mo_324388.periods x y z).2⟩
  · rintro ⟨x, y, z⟩ hp
    by_cases hx : 0 < x
    · simpa [sphere, turnX, hx, add_comm, add_left_comm, add_assoc] using hp
    · simpa [turnX, hx] using hp
  · rintro ⟨x, y, z⟩; by_cases hx : 0 < x <;> simp [turnX, hx]
  · rintro ⟨x, y, z⟩ hp
    by_cases hz : 0 < z
    · simpa [sphere, turnZ, hz, add_comm, add_left_comm, add_assoc] using hp
    · simpa [turnZ, hz] using hp
  · rintro ⟨x, y, z⟩; by_cases hz : 0 < z <;> simp [turnZ, hz]
  · rintro ⟨x, y, z⟩ _ hx hy hz he
    have hn : ¬ 0 < -y := by linarith
    have hh := congrArg Prod.fst he
    simp [turnX, turnZ, hx, hy, hz, hn] at hh
    linarith
