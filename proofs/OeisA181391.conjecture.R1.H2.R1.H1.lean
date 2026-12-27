import OMAReductions.R_OeisA181391_conjecture_R1_H2_R1
open OeisA181391

private def code (t : Option ℕ) : ℕ :=
  match t with
  | none => 0
  | some j => j+1

private def digit (w x : ℕ) := w / (4096^x) % 4096

private theorem write (w x n y : ℕ) (hn : n < 4096) (h : digit w x ≤ n) :
    digit (w + 4096^x * (n - digit w x)) y = if y = x then n else digit w y := by
  by_cases he : y = x
  · subst y
    rw [if_pos rfl]
    unfold digit at *
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod,
      Nat.mod_eq_of_lt (show n - w / 4096 ^ x % 4096 < 4096 by omega),
      Nat.add_sub_of_le h, Nat.mod_eq_of_lt hn]
  rw [if_neg he]
  unfold digit
  rcases lt_or_gt_of_ne he with hy|hy
  · obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 4096 hy
    rw [pow_succ, mul_assoc] at hd
    rw [hd, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    rw [mul_assoc, Nat.add_mul_mod_self_left]
  · obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 4096 (show x+1 ≤ y by omega)
    rw [hv, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, pow_succ,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity)]
    have e : (w / 4096^x + (n - w / 4096^x % 4096)) / 4096 = w / 4096^x / 4096 := by
      omega
    rw [e]

private def next (n x w : ℕ) : ℕ × ℕ :=
  let z := digit w x
  (if z = 0 then 0 else n + 1 - z, w + 4096^x * (n + 1 - z))

private def agrees (n : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 = a n ∧ ∀ y : ℕ, digit p.2 y = code ((state n).lastSeen y) ∧ digit p.2 y ≤ n

private theorem advance (n : ℕ) (p : ℕ × ℕ) (h : agrees n p) (hn : n+1 < 4096) :
    agrees (n+1) (next n p.1 p.2) := by
  have old := h.2 p.1
  constructor
  · dsimp [next]
    rw [old.1, h.1]
    change (if code ((state n).lastSeen (a n)) = 0 then 0 else n+1-code ((state n).lastSeen (a n))) =
      (match (state n).lastSeen (a n) with | some j => n-j | none => 0)
    cases (state n).lastSeen (a n) with
    | none => rfl
    | some j => simp [code]
  · intro y
    dsimp [next]
    rw [write p.2 p.1 (n+1) y hn (by omega)]
    rw [state, step]
    dsimp only
    rw [Function.update_apply, h.1]
    unfold a
    split
    · simp [code]
    · exact ⟨(h.2 y).1, (h.2 y).2.trans (Nat.le_succ _)⟩

private def run (n x w : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x, w)
  | m + 1 =>
    let b := 4096^x
    let z := w / b % 4096
    let d := n+1-z
    run (n+1) (if z = 0 then 0 else d) (w + b*d) m

private theorem correct (n len : ℕ) (p : ℕ × ℕ) (h : agrees n p) (hn : n+len < 4096) :
    agrees (n+len) (run n p.1 p.2 len) := by
  induction len generalizing n p with
  | zero => exact h
  | succ m ih =>
    rw [run, show n+(m+1)=n+1+m by omega]
    exact ih (n+1) (next n p.1 p.2) (advance n p h (by omega)) (by omega)

private theorem start : agrees 0 (0,0) := by
  simp [agrees, a, state, digit, code]

private theorem witness : (run 0 0 0 2997).1 = 1001 := by decide +kernel

theorem OMA.solution : OMA.R_OeisA181391_conjecture_R1_H2_R1.H1 := by
  rintro m _ rfl
  exact ⟨2997, (correct 0 2997 _ start (by decide)).1.symm.trans witness⟩
