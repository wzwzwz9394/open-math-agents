import OMAReductions.R_l_vs_nl_R1

-- Credit: @damred

open OMA.S_l_vs_nl

namespace BinaryScan

variable {q n : ℕ}

/-- A common bound for the lengths of the transition lists. -/
theorem bound (M : NMachine q) :
    ∃ n : ℕ, ∀ s a b, (M.δ s a b).length ≤ n := by
  suffices ∀ l : List (Fin q), ∃ n : ℕ, ∀ s ∈ l, ∀ a b, (M.δ s a b).length ≤ n by
    obtain ⟨n, hn⟩ := this (List.finRange q)
    exact ⟨n, fun s => hn s (List.mem_finRange s)⟩
  intro l
  induction l with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons s l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + (M.δ s none false).length + (M.δ s none true).length +
      (M.δ s (some false) false).length + (M.δ s (some false) true).length +
      (M.δ s (some true) false).length + (M.δ s (some true) true).length, ?_⟩
    intro t ht a b
    rcases List.mem_cons.mp ht with rfl | ht
    · cases a with
      | none => cases b <;> omega
      | some a => cases a <;> cases b <;> omega
    · have h := hn t ht a b
      omega

/-- Each original state has a block of n+1 states, indexed by a cursor. -/
def code (s : Fin q) (i : Fin (n+1)) : Fin (q * (n+1)) :=
  ⟨(n+1) * s.val + i.val, by
    have h := Nat.mul_le_mul_left (n+1) (show s.val + 1 ≤ q from s.isLt)
    rw [Nat.mul_succ, Nat.mul_comm (n+1) q] at h
    omega⟩

def decode (n : ℕ) (u : Fin (q * (n+1))) : Fin q × Fin (n+1) :=
  (⟨u.val / (n+1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr u.isLt⟩,
   ⟨u.val % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩)

theorem decode_code (s : Fin q) (i : Fin (n+1)) : decode n (code s i) = (s, i) := by
  apply Prod.ext
  · apply Fin.ext
    change ((n+1) * s.val + i.val) / (n+1) = s.val
    rw [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  · apply Fin.ext
    change ((n+1) * s.val + i.val) % (n+1) = i.val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

def reset (n : ℕ) : Action q → Action (q * (n+1))
  | .inl v => .inl v
  | .inr (s, b, mi, mw) => .inr (code s (0 : Fin (n+1)), b, mi, mw)

/-- Execute one entry or advance the cursor. An exhausted list has no successors. -/
def choices (s : Fin q) (i : Fin (n+1)) (b : Bool) (xs : List (Action q)) :
    List (Action (q * (n+1))) :=
  if h : i.val < xs.length ∧ i.val < n then
    [reset n (xs[i.val]'(h.1)), .inr (code s (⟨i.val+1, Nat.succ_lt_succ h.2⟩ : Fin (n+1)),
      b, .stay, .stay)]
  else []

def machine (M : NMachine q) (n : ℕ) : NMachine (q * (n+1)) where
  start := code M.start (0 : Fin (n+1))
  δ u a b := choices (decode n u).1 (decode n u).2 b (M.δ (decode n u).1 a b)

theorem binary (M : NMachine q) (n : ℕ) (s : Fin (q * (n+1))) (a : Option Bool) (b : Bool) :
    ((machine M n).δ s a b).length ≤ 2 := by
  unfold machine
  dsimp only
  unfold choices
  split <;> simp

def liftCfg (c : Config q) (i : Fin (n+1)) : Config (q * (n+1)) :=
  ⟨code c.state i, c.inHead, c.work, c.workHead⟩

def actions (M : NMachine q) (x : List Bool) (c : Config q) :=
  M.δ c.state (c.reads x).1 (c.reads x).2

theorem scan (M : NMachine q) (x : List Bool) (c : Config q) (i : Fin (n+1)) :
    actions (machine M n) x (liftCfg c i) =
      choices c.state i (c.work c.workHead) (actions M x c) := by
  change choices (decode n (code c.state i)).1 (decode n (code c.state i)).2 _
    (M.δ (decode n (code c.state i)).1 _ _) = _
  rw [decode_code]
  rfl

theorem stay (c : Config q) (i j : Fin (n+1)) :
    (liftCfg c i).next (code c.state j) (c.work c.workHead) .stay .stay = liftCfg c j := by
  unfold Config.next liftCfg
  dsimp only
  rw [Function.update_eq_self]
  rfl

/-- Project any computation, deleting cursor advances. -/
theorem project (M : NMachine q) (x : List Bool) {z : Config (q * (n+1))}
    (hz : (machine M n).Reachable x z) :
    ∃ c : Config q, ∃ i : Fin (n+1), M.Reachable x c ∧ z = liftCfg c i := by
  unfold NMachine.Reachable at hz
  induction hz with
  | refl => exact ⟨Config.init M.start, 0, .refl, rfl⟩
  | tail h st ih =>
    obtain ⟨c, i, hc, rfl⟩ := ih
    obtain ⟨s, b, mi, mw, hs, rfl⟩ := st
    change (Sum.inr (s, b, mi, mw) : Action _) ∈ actions (machine M n) x (liftCfg c i) at hs
    rw [scan, choices] at hs
    split at hs
    next hi =>
      rcases List.mem_cons.mp hs with he | he
      · generalize ha : (actions M x c)[i.val]'(hi.1) = a at he
        have hm : a ∈ actions M x c := ha ▸ List.getElem_mem hi.1
        rcases a with v | ⟨t, w, u, v⟩
        · cases he
        · simp only [reset, Sum.inr.injEq, Prod.mk.injEq] at he
          obtain ⟨hs', hb, hu, hv⟩ := he
          subst s
          subst b
          subst mi
          subst mw
          exact ⟨c.next t w u v, 0, .tail hc ⟨t, w, u, v, hm, rfl⟩, rfl⟩
      · simp only [List.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨c, _, hc, stay c i _⟩
    next => cases hs

/-- Every cursor up to the end of the current list can be reached by stays. -/
theorem advance (M : NMachine q) (x : List Bool) (c : Config q)
    (hc : (machine M n).Reachable x (liftCfg c 0))
    (j : ℕ) (hj : j < n+1) (hl : j ≤ (actions M x c).length) :
    (machine M n).Reachable x (liftCfg c ⟨j, hj⟩) := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    let i : Fin (n+1) := ⟨j, by omega⟩
    have hr : (machine M n).Reachable x (liftCfg c i) := ih i.isLt (by omega)
    refine Relation.ReflTransGen.tail hr
      ⟨code c.state (⟨j+1, hj⟩ : Fin (n+1)), c.work c.workHead, .stay, .stay, ?_, ?_⟩
    · change _ ∈ actions (machine M n) x (liftCfg c i)
      have h : i.val < (actions M x c).length ∧ i.val < n := ⟨hl, Nat.lt_of_succ_lt_succ hj⟩
      rw [scan, choices, dif_pos h]
      exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr rfl))
    · exact (stay c i ⟨j+1, hj⟩).symm

theorem select (M : NMachine q) (x : List Bool) (c : Config q)
    (hn : ∀ s a b, (M.δ s a b).length ≤ n)
    (hc : (machine M n).Reachable x (liftCfg c 0))
    (a : Action q) (ha : a ∈ actions M x c) :
    ∃ i : Fin (n+1), (machine M n).Reachable x (liftCfg c i) ∧
      reset n a ∈ actions (machine M n) x (liftCfg c i) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hjn : j < n := Nat.lt_of_lt_of_le hj (hn _ _ _)
  let i : Fin (n+1) := ⟨j, by omega⟩
  refine ⟨i, advance M x c hc j i.isLt (Nat.le_of_lt hj), ?_⟩
  rw [scan, choices, dif_pos (show i.val < (actions M x c).length ∧ i.val < n from ⟨hj, hjn⟩)]
  exact List.mem_cons.mpr (.inl rfl)

/-- Simulate each old step by seeking its index and taking that entry. -/
theorem simulate (M : NMachine q) (x : List Bool) (hn : ∀ s a b, (M.δ s a b).length ≤ n)
    {c : Config q} (hc : M.Reachable x c) :
    (machine M n).Reachable x (liftCfg c 0) := by
  unfold NMachine.Reachable at hc
  induction hc with
  | refl => exact .refl
  | @tail c d _ st ih =>
    obtain ⟨t, w, u, v, ha, rfl⟩ := st
    obtain ⟨i, hi, he⟩ := select M x c hn ih (.inr (t, w, u, v)) ha
    exact .tail hi ⟨code t (0 : Fin (n+1)), w, u, v, he, rfl⟩

theorem accepts (M : NMachine q) (x : List Bool) (hn : ∀ s a b, (M.δ s a b).length ≤ n) :
    M.Accepts x ↔ (machine M n).Accepts x := by
  constructor
  · rintro ⟨c, hc, ha⟩
    obtain ⟨i, hi, he⟩ := select M x c hn (simulate M x hn hc) (.inl true) ha
    exact ⟨liftCfg c i, hi, he⟩
  · rintro ⟨z, hz, ha⟩
    obtain ⟨c, i, hc, rfl⟩ := project M x hz
    refine ⟨c, hc, ?_⟩
    change (Sum.inl true : Action _) ∈ actions (machine M n) x (liftCfg c i) at ha
    rw [scan, choices] at ha
    split at ha
    next hi =>
      rcases List.mem_cons.mp ha with he | he
      · generalize heq : (actions M x c)[i.val]'(hi.1) = a at he
        have hm : a ∈ actions M x c := heq ▸ List.getElem_mem hi.1
        rcases a with v | ⟨t, w, u, v⟩
        · cases he
          exact hm
        · cases he
      · simp at he
    next => cases ha

end BinaryScan

theorem OMA.solution : OMA.R_l_vs_nl_R1.H1 := by
  intro L hL
  obtain ⟨q, M, k, hk⟩ := hL
  obtain ⟨n, hn⟩ := BinaryScan.bound M
  refine ⟨q * (n+1), BinaryScan.machine M n, k, BinaryScan.binary M n, ?_⟩
  intro x
  refine ⟨?_, (hk x).2.trans (BinaryScan.accepts M x hn)⟩
  intro z hz
  obtain ⟨c, i, hc, rfl⟩ := BinaryScan.project M x hz
  exact (hk x).1 c hc
