import OMAReductions.R_mo_338963_R1_H2_R1
import Mathlib

-- Step mo-338963.R1.H2.R1.H1: hypothesis H1 of reduction mo-338963.R1.H2.R1
-- Credit: @Falcury
-- H1 := ∀ n k j : ℕ, n ≤ 300 → 8 ≤ n → (¬ IsPrimePow n ∨ 2 ∣ n) →     3 ≤ k → k ≤ n - 3 → 2 ≤ j → 2 * j ≤ n - 1 →     2 * (n - 2) * (n - 1).choose j ≠ (n - 2 - k) * (k - 1) * (k - 2) * n.choose k

/-!
McVey's question on MathOverflow 338963, finite X₁ vs X₃ case.
This includes the odd prime powers as well. Scale both degrees by 2(n−2).
For each n we generate the relevant binomial coefficients by exact division,
using symmetry to traverse the upper half of the k range in reverse order.
Each half and the j column are verified to be increasing (weakly suffices).
A merge then rules out all equalities in linear time per row.
-/

namespace DegreeMerge

def column (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | r+1, i, c => f i c :: column n f r (i+1) (c*(n-i)/(i+1))

def ordered : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (a ≤ b) && ordered b t

def sweep : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _+1, [], _ => true
  | _+1, _::_, [] => true
  | r+1, a::as, b::bs =>
    if a < b then sweep r as (b::bs)
    else if b < a then sweep r (a::as) bs else false

def scale (n k c : ℕ) := (n-2-k)*(k-1)*(k-2)*c

def left (n : ℕ) := column (n-1) (fun _ c => 2*(n-2)*c)
  ((n-1)/2-1) 2 ((n-1)*(n-2)/2)

def lower (n : ℕ) := column n (scale n) (n/2-2) 3 (n*(n-1)*(n-2)/6)

def upper (n : ℕ) := column n (fun i => scale n (n-i)) ((n-1)/2-2) 3 (n*(n-1)*(n-2)/6)

def check (n : ℕ) : Bool :=
  let a := left n
  let b := lower n
  let c := upper n
  ordered 0 a && ordered 0 b && ordered 0 c && sweep n a b && sweep n a c

def block (base : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => check (base+t) && block base t
lemma column_mem (n i j r : ℕ) (f : ℕ → ℕ → ℕ)
    (lo : i ≤ j) (hi : j < i+r) :
    f j (n.choose j) ∈ column n f r i (n.choose i) := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [column, List.mem_cons]
    by_cases h : i = j
    · subst j
      exact Or.inl rfl
    right
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega : 0 < i+1)]
    exact ih _ (by omega) (by omega)

lemma choose_three (n : ℕ) : n.choose 3 = n*(n-1)*(n-2)/6 := by
  have two : n.choose 2 * 2 = n*(n-1) := by
    simpa using Nat.choose_succ_right_eq n 1
  have three : n.choose 3 * 3 = n.choose 2 * (n-2) := Nat.choose_succ_right_eq n 2
  rw [← two,show n.choose 2 * 2 * (n-2) = n.choose 2 * (n-2) * 2 by ring,
      ← three,mul_assoc,show (3:ℕ)*2 = 6 by decide,Nat.mul_div_cancel _ (by decide : 0 < 6)]

lemma bound {lo z : ℕ} {l : List ℕ} (h : ordered lo l = true) (hz : z ∈ l) :
    lo ≤ z := by
  induction l generalizing lo with
  | nil => simp at hz
  | cons a t ih =>
    rw [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl|e
    · exact h.1
    exact h.1.trans (ih h.2 e)

lemma sweep_sound {r : ℕ} {a b : List ℕ} {u v : ℕ}
    (ha : ordered u a = true) (hb : ordered v b = true)
    (h : sweep r a b = true) : List.Disjoint a b := by
  induction r generalizing a b u v with
  | zero => simp [sweep] at h
  | succ r ih =>
    cases a with
    | nil => simp
    | cons x xs =>
      cases b with
      | nil => simp
      | cons y ys =>
        rw [sweep] at h
        have ha' := ha
        have hb' := hb
        rw [ordered, Bool.and_eq_true] at ha hb
        intro z h1 h2
        split at h
        · rename_i xy
          rcases List.mem_cons.mp h1 with rfl|hz
          · rcases List.mem_cons.mp h2 with rfl|hz
            · exact lt_irrefl _ xy
            exact xy.not_ge (bound hb.2 hz)
          exact ih ha.2 hb' h hz h2
        split at h
        · rename_i yx
          rcases List.mem_cons.mp h2 with rfl|hz
          · rcases List.mem_cons.mp h1 with rfl|hz
            · exact lt_irrefl _ yx
            exact yx.not_ge (bound ha.2 hz)
          exact ih ha' hb.2 h h1 hz
        contradiction
lemma exclusion {n j k : ℕ} (h : check n = true) (hk : 3 ≤ k)
    (ht : k ≤ n-3) (hj : 2 ≤ j) (hu : 2*j ≤ n-1) :
    2*(n-2)*(n-1).choose j ≠ (n-2-k)*(k-1)*(k-2)*n.choose k := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,ab⟩,ac⟩ := h
  have hj' : 2*(n-2)*(n-1).choose j ∈ left n := by
    unfold left
    have e : (n-1).choose 2 = (n-1)*(n-2)/2 := by rw [Nat.choose_two_right,Nat.sub_sub]
    rw [← e]
    exact column_mem _ _ j _ _ hj (by omega)
  intro eq
  rw [eq] at hj'
  by_cases hk' : k ≤ n/2
  · apply sweep_sound ha hb ab hj'
    unfold lower
    rw [← choose_three]
    exact column_mem n 3 k _ (scale n) hk (by omega)
  apply sweep_sound ha hc ac hj'
  unfold upper
  rw [← choose_three]
  have hmem := column_mem n 3 (n-k) ((n-1)/2-2) (fun i => scale n (n-i))
    (by omega) (by omega)
  rw [Nat.choose_symm (by omega : k ≤ n)] at hmem
  simpa only [scale,Nat.sub_sub_self (by omega : k ≤ n)] using hmem

lemma check_of_block {base count n : ℕ} (h : block base count = true)
    (lo : base ≤ n) (hi : n < base+count) : check n = true := by
  induction count with
  | zero => omega
  | succ t ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases e : n = base+t
    · subst n
      exact h.1
    exact ih h.2 (by omega)


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem upTo96 : block 8 89 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem upTo145 : block 97 49 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem upTo187 : block 146 42 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem upTo221 : block 188 34 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem upTo249 : block 222 28 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem upTo276 : block 250 27 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem upTo300 : block 277 24 = true := by decide +kernel

theorem range_check {n : ℕ} (lo : 8 ≤ n) (hi : n ≤ 300) : check n = true := by
  by_cases h96 : n ≤ 96
  · exact check_of_block upTo96 (by omega) (by omega)
  by_cases h145 : n ≤ 145
  · exact check_of_block upTo145 (by omega) (by omega)
  by_cases h187 : n ≤ 187
  · exact check_of_block upTo187 (by omega) (by omega)
  by_cases h221 : n ≤ 221
  · exact check_of_block upTo221 (by omega) (by omega)
  by_cases h249 : n ≤ 249
  · exact check_of_block upTo249 (by omega) (by omega)
  by_cases h276 : n ≤ 276
  · exact check_of_block upTo276 (by omega) (by omega)
  exact check_of_block upTo300 (by omega) (by omega)

end DegreeMerge

theorem OMA.solution : OMA.R_mo_338963_R1_H2_R1.H1 := by
  intro n k j hi lo _ hk ht hj hu
  exact DegreeMerge.exclusion (DegreeMerge.range_check lo hi) hk ht hj hu
