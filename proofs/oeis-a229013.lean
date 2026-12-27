import OMAStatements.S_oeis_a229013

namespace MedianWindows

open OMA.S_oeis_a229013 Finset PowerSeries

def Good (n x y z : ℕ) : Prop := x ≤ n ∧ y ≤ n ∧ z ≤ n ∧
  0 < x+y ∧ 0 < y+z ∧ x+y < 2*n ∧ y+z < 2*n ∧ z < n+x ∧ x < n+z

lemma mem_outputs {n x y z : ℕ} (hn : 0 < n) :
    (x,y,z) ∈ (univ.filter (NoAdjEq (n := n))).image medians ↔ Good n x y z := by
  simp only [mem_image, mem_filter, mem_univ, true_and, medians, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl, rfl⟩
    simp [NoAdjEq,Fin.forall_fin_succ,Fin.ext_iff] at hv
    unfold Good med3
    omega
  · intro hg
    unfold Good at hg
    let X' : Fin (n+1) := ⟨x,by omega⟩
    let Y : Fin (n+1) := ⟨y,by omega⟩
    let Z : Fin (n+1) := ⟨z,by omega⟩
    let N := Fin.last n
    rcases (by omega : (0 < x ∧ y < z) ∨ (x < n ∧ z < y) ∨ (0 < x ∧ 0 < y ∧ y < n ∧ z = y) ∨ (x = 0 ∧ 0 < y ∧ z < n) ∨ (x = n ∧ y < n ∧ 0 < z)) with h' | h' | h' | h' | h'
    refine ⟨![X',0,N,Y,Z],?_⟩
    rotate_left
    refine ⟨![X',N,0,Y,Z],?_⟩
    rotate_left
    refine ⟨![X',0,N,Y,0],?_⟩
    rotate_left
    refine ⟨![0,Y,0,N,Z],?_⟩
    rotate_left
    refine ⟨![N,Y,N,0,Z],?_⟩
    all_goals
      simp only [NoAdjEq,Fin.forall_fin_succ,Fin.forall_fin_zero,ne_eq,Fin.ext_iff,and_true]
      dsimp [med3,X',Y,Z,N]
      omega

def pairs (n y : ℕ) : Finset (ℕ × ℕ) :=
  if y = 0 then Icc 1 n ×ˢ Icc 1 n
  else if y = n then range n ×ˢ range n
  else ((range (n+1) ×ˢ range (n+1)).erase (0,n)).erase (n,0)

theorem count {n : ℕ} (hn : 1 ≤ n) : (a n : ℤ) = n^3 + 3*n^2 - 3*n + 1 := by
  have e : a n = ∑ y ∈ range (n+1), #(pairs n y) := by
    rw [a, card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := range (n+1))]
    · refine sum_congr rfl fun y hy => ?_
      rw [← card_image_of_injective _ (f := fun p : ℕ × ℕ => (p.1,y,p.2)) (by intro ⟨a,b⟩ ⟨c,d⟩ h; simp_all)]
      congr
      ext ⟨x,b,z⟩
      rw [mem_range] at hy
      simp only [mem_filter, mem_outputs hn, mem_image, Prod.exists, Prod.mk.injEq, pairs]
      split_ifs <;> simp [Good] <;> omega
    · rintro ⟨x,y,z⟩ h
      simp [((mem_outputs hn).1 h).2.1]
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [e, sum_range_succ, sum_range_succ', sum_congr rfl fun j hj => (show #(pairs (k+1) (j+1)) = k*k+4*k+2 by
    have := mem_range.1 hj
    rw [pairs, if_neg (by omega), if_neg (by omega), card_erase_of_mem (by simp), card_erase_of_mem (by simp)]
    simp [Nat.sub_sub]
    exact Nat.sub_eq_of_eq_add (by ring))]
  simp [pairs, sq]
  ring


theorem backward (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 4*a (n-1) - 6*a (n-2) + 4*a (n-3) - a (n-4) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+5 := ⟨n-5, by omega⟩
  simp [count]
  ring

theorem generating : mk (fun n => (a n : ℚ)) * (1-X)^4 = X*(2-X)*(1+4*X+X^2) := by
  have h (n) (h : 1 ≤ n) : (a n : ℚ) = n^3 + 3*n^2 - 3*n + 1 := by exact_mod_cast count h
  have h0 : a 0 = 0 := by decide
  generalize a = f at h h0 ⊢
  ext (_|_|_|_|_|m) <;>
    simp (disch := omega) [h0,h,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat C] <;> norm_num
  ring

end MedianWindows

theorem OMA.solution : type_of% @OMA.S_oeis_a229013.main :=
  ⟨fun _ => MedianWindows.count, MedianWindows.generating, MedianWindows.backward⟩
