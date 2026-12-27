import OMAStatements.S_mo_438896
import Mathlib.Tactic

open OMA.S_mo_438896

private theorem evalRun {n} (h j : ℕ) (s : Bool) (x : ZMod n) :
    run h (s,x) j = (s, if s then x-(h % 2^j : ℕ) else x+(h % 2^j : ℕ)) := by
  induction j with
  | zero => cases s <;> simp [run,Nat.mod_one]
  | succ j ih =>
    have b := Nat.mod_lt (h / 2^j) (by decide : 0 < 2)
    rw [run, ih, Nat.mod_pow_succ]
    rcases (show h / 2^j % 2 = 0 ∨ h / 2^j % 2 = 1 by omega) with he|he <;>
      cases s <;> simp [he,cross] <;> ring

private theorem evalArrive {m d} (hd : m+1 ≤ 2^d) (s : Bool) (x h : ZMod (m+1)) (b : Bool) :
    arrive d (s,x) (h,b) = (if b then !s else s, if s then x-h else x+h) := by
  have ht := lt_of_lt_of_le (ZMod.val_lt h) hd
  cases b <;> cases s <;> simp [arrive,evalRun,Nat.mod_eq_of_lt ht,cross]

private theorem travel {n s : ℕ} (hs : s < n) : scanCost n s ≤ 7*n := by
  have position (i : ℕ) (h : i < n) : (i+s)%n = if i+s < n then i+s else i+s-n := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have bound := Finset.sum_le_sum (s := Finset.range (n-1))
    (g := fun i => 2 + if i = n-1-s then n else 0)
    (f := fun i => 1 + Nat.dist ((i+s)%n) ((i+1+s)%n)) (by
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [position i (by omega),position (i+1) (by omega),Nat.dist]
      split_ifs <;> omega)
  have single : (∑ i ∈ Finset.range (n-1), if i = n-1-s then n else 0) ≤ n := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul] at bound
  unfold scanCost
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  have := Nat.mod_lt (n-1+s) (by omega : 0 < n)
  rw [Nat.mod_eq_of_lt hs]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_438896.main := by
  intro m d hd
  have labels (p : Pos (m+1)) : Function.Bijective (arrive d p) := by
    obtain ⟨s,x⟩ := p
    constructor
    · rintro ⟨h,b⟩ ⟨k,c⟩ eq
      rw [evalArrive hd,evalArrive hd] at eq
      cases s <;> cases b <;> cases c <;> simp_all
    · rintro ⟨t,y⟩
      refine ⟨(if s then x-y else y-x,decide (s ≠ t)),?_⟩
      rw [evalArrive hd]
      cases s <;> cases t <;> simp
  refine ⟨fun _ hs => travel hs, labels, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h,b⟩
    constructor
    · rintro ⟨s,x⟩ ⟨t,y⟩ eq
      change arrive d (s,x) (h,b) = arrive d (t,y) (h,b) at eq
      rw [evalArrive hd,evalArrive hd] at eq
      cases s <;> cases t <;> cases b <;> simp_all
    · rintro ⟨t,y⟩
      let s := if b then !t else t
      refine ⟨(s,if s then y+h else y-h),?_⟩
      change arrive d (s,if s then y+h else y-h) (h,b) = (t,y)
      rw [evalArrive hd]
      cases t <;> cases b <;> simp [s]
  · intro x y s t
    obtain ⟨u, hu⟩ := (labels (s,x)).2 (t,y)
    exact ⟨u, hu, fun v hv => (labels (s,x)).1 (hv.trans hu.symm)⟩
  · intro passes i j
    have hi := i.isLt
    have hj := j.isLt
    unfold visitCost
    exact Nat.mul_le_mul_left _ (by omega)
  · intro passes
    unfold visitBudget visitCost
    ring
