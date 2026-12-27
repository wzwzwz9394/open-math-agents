import OMAStatements.S_oeis_a264201
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_oeis_a264201 List

def low (k : ℤ) (n : ℕ) := (values 3 n).filter fun x => x < k * scale 3 n

theorem noneLow (n) : low 0 n = [] := by
  have h (x) (hx : x ∈ values 3 n) : 0 < x := by
    induction n generalizing x with
    | zero => simp [values] at hx; omega
    | succ n ih =>
      rw [values, mem_append] at hx
      have d : 0 < scale 3 n := pow_pos (by decide : (0:ℤ)<3) n
      rcases hx with h|h
      · obtain ⟨y,hy,rfl⟩ := mem_map.mp h
        have := ih y hy
        omega
      · exact ih _ (mem_filter.mp h).1
  apply eq_nil_iff_forall_not_mem.mpr
  intro x hx
  simp [low] at hx
  exact (h x hx.1).not_gt hx.2

def joinLow (n : ℕ) (u : List ℤ) :=
  u.map (fun x => 3*(x+scale 3 n)) ++ low 3 n

theorem step {k : ℤ} (hk : 0 < k) (n) :
    low k (n+1) = joinLow n (low (k-1) n) := by
  unfold low joinLow
  rw [values,filter_append,filter_map,filter_filter]
  have s : scale 3 (n+1) = 3 * scale 3 n := pow_succ' _ _
  have a : 3 * scale 3 n ≤ k * scale 3 (n+1) := by
    rw [← s]
    exact le_mul_of_one_le_left (pow_pos (by decide : (0:ℤ)<3) _).le hk
  congr 1
  · congr 1
    apply filter_congr
    intro x _
    simp only [Function.comp_apply, decide_eq_decide, s, sub_mul, one_mul, mul_left_comm k 3]
    omega
  · unfold low
    apply filter_congr
    intro x _
    by_cases h : x < 3 * scale 3 n
    · simp [h, h.trans_le a]
    · simp [h]

-- Apply the same recurrence to the sum and the scaled length
-- of every threshold list. Both are linear under the update.
def R (f : ℕ → ℤ) := f 6 = 4*f 5 + 9*f 4 + 18*f 3 - 81*f 2 - 162*f 1 - 243*f 0
def P (n : ℕ) (u : ℕ → List ℤ) :=
  R (fun i => (u (n+i)).sum) ∧ R (fun i => scale 3 (n+i) * (u (n+i)).length)

theorem propagate {n} {u v : ℕ → List ℤ} (h : P n u) (g : P n (low 3))
    (e : ∀ j, v (j+1) = joinLow j (u j)) : P (n+1) v := by
  have d (k) (w : List ℤ) :
      (w.map (fun x => 3*(x+scale 3 k))).sum = 3*w.sum + 3*scale 3 k*w.length := by
    induction w with
    | nil => simp
    | cons x w ih => simp only [map_cons,sum_cons,length_cons,Nat.cast_succ,ih]; ring
  have s (j) : scale 3 (j+1) = 3 * scale 3 j := pow_succ' _ _
  simp only [P,R,Nat.succ_add,e,joinLow,sum_append,d,length_append,length_map,Nat.cast_add,Nat.add_zero] at h g ⊢
  simp only [s] at h g ⊢
  constructor
  · linear_combination 3*(h.1+h.2)+g.1
  · linear_combination 3*(h.2+g.2)

theorem allP (n) : P n (values 3) ∧ P n (low 1) ∧ P n (low 2) ∧ P n (low 3) := by
  induction n with
  | zero => unfold P R; decide +kernel
  | succ n ih =>
    obtain ⟨z,x,y,z₁⟩ := ih
    have q : P n (low 0) := by simp [P,R,noneLow]
    exact ⟨propagate z z₁ (fun _ => by rw [values]; rfl),propagate q z₁ (step (k:=1) (by decide)),
      propagate x z₁ (step (k:=2) (by decide)),
      propagate y z₁ (step (k:=3) (by decide))⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a264201.main := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero => decide
  | succ k =>
    exact (allP k).1.1
