import OMAStatements.S_mo_168131
-- Earlier partial proof by: gemini-4-neon-xhigh

open OMA.S_mo_168131 MeasureTheory Finset Polynomial
open scoped BigOperators Matrix

namespace OMA.Proof_mo_168131

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.lean (via LTS Wiki)
private def R1_H1 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), (∀ j ≤ n, 0 ≤ a j) →
    (∑ j ∈ range (n+1), (2*(j : ℝ)+1) * a j) = 1 →
    (∀ j ≤ n, (∑ i ∈ range j, (2*(i : ℝ)+1) * a i) +
      (n+(j : ℝ)+1) * a j ≤ 1) →
    (∑ j ∈ range (n+1), (2*(j : ℝ)+1) * (a j)^2) ≤ 1 / (2*(n : ℝ)+1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.lean (via LTS Wiki)
private def R1_H2 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  let S := fun n j l : ℕ => ∑ k ∈ range (n+1), u n j l k / (n+1+(k : ℝ))
  ∀ n j l : ℕ, j ≤ n → l ≤ n →
    (∑ i ∈ range j, (2*(i : ℝ)+1) * S n i l) +
      (n+(j : ℝ)+1) * S n j l = ∑ k ∈ range (n+1), u n j l k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.lean (via LTS Wiki)
private def R1_H3 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  let S := fun n j l : ℕ => ∑ k ∈ range (n+1), u n j l k / (n+1+(k : ℝ))
  ∀ d : ℕ, 1 ≤ d →
    ∀ (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
      (D : SU2 →* Matrix.unitaryGroup (Fin d) ℂ),
      Continuous (fun g : SU2 => (D g : Matrix (Fin d) (Fin d) ℂ)) →
      IsIrreducibleRep D →
      let n := d - 1
      ∃ e : Fin d → ℂ, IsUnitVec e ∧ IsHighestWeight D e ∧
        (∀ g : SU2, F μ D (Matrix.mulVec (D g : Matrix (Fin d) (Fin d) ℂ) e) =
          1 / (2*(n : ℝ)+1)) ∧
        ∀ ψ : Fin d → ℂ, IsUnitVec ψ → ∃ a q : ℕ → ℝ,
          (∀ j ≤ n, 0 ≤ a j) ∧ (∀ l ≤ n, 0 ≤ q l) ∧
          (∑ j ∈ range (n+1), (2*(j : ℝ)+1) * a j) = 1 ∧
          (∑ l ∈ range (n+1), q l) = 1 ∧
          (∀ j ≤ n, a j = ∑ l ∈ range (n+1), S n j l * q l) ∧
          F μ D ψ = ∑ j ∈ range (n+1), (2*(j : ℝ)+1) * (a j)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.lean (via LTS Wiki)
private def R1_H4 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  ∀ n j l : ℕ, j ≤ n → l ≤ n → (∑ k ∈ range (n+1), u n j l k) ≤ 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.lean (via LTS Wiki)
private theorem R1_main : R1_H1 → R1_H2 → R1_H3 → R1_H4 → type_of% @OMA.S_mo_168131.main := by
  intro h₁ h₂ h₃ h₄ d hd μ _ _ D hD hi
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  let u := fun n j l k : ℕ => (-1 : ℝ)^(n+j+l+k) * c j k * c l k / c n k
  let S := fun n j l : ℕ => ∑ k ∈ range (n+1), u n j l k / (n+1+(k : ℝ))
  let n := d - 1
  obtain ⟨e,he,hw,hg,hψ⟩ := h₃ d hd μ D hD hi
  refine ⟨e,he,hw,fun g ψ hp => ?_⟩
  obtain ⟨a,q,ha,hq,sa,sq,link,eq⟩ := hψ ψ hp
  rw [hg,eq]
  apply h₁ n a ha sa
  intro j hj
  have b (l : ℕ) (hl : l ∈ range (n+1)) :
      ((∑ i ∈ range j, (2*(i : ℝ)+1)*S n i l) + (n+(j : ℝ)+1)*S n j l) * q l ≤ q l := by
    have le := Nat.le_of_lt_succ (mem_range.mp hl)
    exact mul_le_of_le_one_left (hq l le) ((h₂ n j l hj le).trans_le (h₄ n j l hj le))
  have hs := (sum_le_sum b).trans_eq sq
  simp only [add_mul (∑ i ∈ range j, _) _ _,sum_add_distrib,Finset.sum_mul,mul_assoc] at hs
  rw [sum_comm] at hs
  rw [link j hj]
  have e' : (∑ i ∈ range j, (2*(i : ℝ)+1) * a i) =
      ∑ i ∈ range j, (2*(i : ℝ)+1) * ∑ l ∈ range (n+1), S n i l * q l := by
    exact sum_congr rfl fun i h => congrArg _ (link i ((mem_range.mp h).le.trans hj))
  rw [e']
  simpa only [← mul_sum] using hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H1.lean (via LTS Wiki)
private theorem proof_R1_H1 : R1_H1 := by
  intro n a ha mass pref
  let P := fun j : ℕ => ∑ i ∈ range j, (2*(i : ℝ)+1) * a i
  let f := fun j => 2 * P j - (P j)^2
  have point (j : ℕ) (hj : j ∈ range (n+1)) :
      (2*(n : ℝ)+1) * ((2*(j : ℝ)+1) * (a j)^2) ≤ f (j+1) - f j := by
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    have h : P j + (n+(j : ℝ)+1) * a j ≤ 1 := pref j le
    have e : P (j+1) = P j + (2*(j : ℝ)+1)*a j := sum_range_succ _ _
    unfold f
    rw [e]
    have hn := ha j le
    have v := mul_le_mul_of_nonneg_right h
      (show 0 ≤ 2 * (2*(j : ℝ)+1)*a j by positivity)
    linarith only [v]
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  apply le_trans (sum_le_sum point)
  rw [sum_range_sub]
  have z : P 0 = 0 := by simp [P]
  have t : P (n+1) = 1 := mass
  norm_num [f,z,t]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H2.lean (via LTS Wiki)
private theorem stepC (j k : ℕ) :
    ((j+1).choose k : ℝ) * ((j+1+k).choose k : ℝ) * (j+1-(k : ℝ)) =
    (j.choose k : ℝ) * ((j+k).choose k : ℝ) * (j+1+(k : ℝ)) := by
  by_cases h : k ≤ j+1
  · have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq j k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at a
    push_cast at a
    have b := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (j+k) k)
    rw [show j+k+1-k = j+1 by omega,show j+k+1 = j+1+k by omega] at b
    push_cast at b
    linear_combination - ((j+1+k).choose k : ℝ) * a - (j.choose k : ℝ) * b
  simp [Nat.choose_eq_zero_of_lt (show j+1 < k by omega),Nat.choose_eq_zero_of_lt (show j < k by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H2.lean (via LTS Wiki)
private theorem proof_R1_H2 : R1_H2 := by
  unfold R1_H2
  intro c u S n j l hj _
  have aux (i k : ℕ) : u n (i+1) l k * (i+1-(k : ℝ)) =
      -u n i l k * (i+1+(k : ℝ)) := by
    have e : c (i+1) k * (i+1-(k : ℝ)) = c i k * (i+1+(k : ℝ)) := stepC i k
    unfold u
    rw [show n+(i+1)+l+k = n+i+l+k+1 by omega,pow_succ]
    linear_combination (norm := ring) (-(-1 : ℝ)^(n+i+l+k) * c l k / c n k) * e
  induction j with
  | zero =>
    simp only [sum_range_zero, zero_add, Nat.cast_zero, add_zero]
    unfold S
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    cases k with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      field_simp
    | succ k => simp [u,c]
  | succ j ih =>
    rw [sum_range_succ,eq_sub_of_add_eq (ih (by omega))]
    unfold S
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    have hn : (n : ℝ)+1+k ≠ 0 := by positivity
    field_simp
    linear_combination aux j k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.lean (via LTS Wiki)
private def H4R1_H1 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  ∀ l i : ℕ, i < l →
    (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) =
      (-1 : ℝ)^i * c l (i+1) / 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.lean (via LTS Wiki)
private def H4R1_H2 : Prop :=
  let c := fun j k : ℕ => (j.choose k : ℝ) * (j+k).choose k
  ∀ n j k : ℕ, k ≤ j → j ≤ n →
    (∏ h ∈ Ico j n, ((h : ℝ)+1-k) / ((h : ℝ)+1+k)) = c j k / c n k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.lean (via LTS Wiki)
private def H4R1_H3 : Prop :=
  ∀ (l : ℕ) (M : Matrix (Fin l) (Fin l) ℝ) (s : ℕ → ℝ),
    (∀ i < l, 0 ≤ s i) → s 0 ≤ 1 → Antitone s →
    M.charpoly = ∏ i ∈ range l, (X - C ((-1 : ℝ)^i * s i)) →
    0 ≤ M.trace ∧ M.trace ≤ 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.lean (via LTS Wiki)
private def H4R1_H4 : Prop :=
  ∀ n j l : ℕ, l ≤ j → j ≤ n →
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    let M : Matrix (Fin l) (Fin l) ℝ :=
      Matrix.of fun i h => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1))
    ∃ s : ℕ → ℝ, (∀ i < l, 0 ≤ s i) ∧ s 0 ≤ 1 ∧ Antitone s ∧
      M.charpoly = ∏ i ∈ range l, (X - C ((-1 : ℝ)^i * s i))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.lean (via LTS Wiki)
private theorem H4R1_main : H4R1_H1 → H4R1_H2 → H4R1_H3 → H4R1_H4 → R1_H4 := by
  intro ha hb ht hs
  unfold R1_H4
  intro c u n j l hj hl
  let f := fun j l k : ℕ => (-1 : ℝ)^k * c j k * c l k / c n k
  have bound (j l : ℕ) (h : l ≤ j) (hn : j ≤ n) :
      |∑ k ∈ range (n+1), f j l k| ≤ 1 := by
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    let M : Matrix (Fin l) (Fin l) ℝ :=
      Matrix.of fun i h => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1))
    obtain ⟨s,hp,ho,hm,he⟩ := hs n j l h hn
    obtain ⟨hlo,hhi⟩ := ht l M s hp ho hm he
    have tr : M.trace = ∑ i ∈ range l, d i := by
      rw [Matrix.trace, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      change d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(i.val+1)) = d i
      field_simp
      ring
    have eq : ∑ k ∈ range n, f j l (k+1) = -2 * M.trace := by
      rw [tr, mul_sum]
      refine Eq.trans (sum_subset (range_mono (h.trans hn)) ?_).symm ?_
      · intro i _ hi
        have hlt : l < i+1 := by simp at hi; omega
        simp [f,c,Nat.choose_eq_zero_of_lt hlt]
      refine sum_congr rfl fun i hi => ?_
      have hil := mem_range.mp hi
      unfold d f
      have b := hb n j (i+1) (by omega) hn
      rw [Nat.cast_add,Nat.cast_one] at b
      rw [ha l i hil,b,pow_succ]
      unfold c
      ring
    rw [sum_range_succ',eq,show f j l 0 = 1 by simp [f,c]]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have key : |∑ k ∈ range (n+1), f j l k| ≤ 1 := by
    rcases le_total l j with h|h
    · exact bound j l h hj
    have eq : f j l = f l j := by funext k; unfold f; ring
    rw [eq]
    exact bound l j h hl
  have eq : (∑ k ∈ range (n+1), u n j l k) =
      (-1 : ℝ)^(n+j+l) * ∑ k ∈ range (n+1), f j l k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold u f
    rw [pow_add]
    ring
  rw [eq]
  apply le_trans (le_abs_self _)
  rw [abs_mul, abs_neg_one_pow, one_mul]
  exact key

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem baseFactor (i : ℕ) :
    (∏ h ∈ range i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) =
      (-1 : ℝ)^i * ((i+1+i).choose i : ℝ) := by
  have top : (∏ h ∈ range i, ((h : ℝ)+1+(i+1))) =
      (i.factorial : ℝ) * ((i+1+i).choose i : ℝ) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose (i+1) i)
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_mul] at e
    rw [← e]
    refine prod_congr rfl fun h _ => ?_
    push_cast
    ring
  have bot : (∏ h ∈ range i, ((h : ℝ)-i)) = (-1 : ℝ)^i * i.factorial := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose 0 i)
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,zero_add i,Nat.choose_self,mul_one] at e
    rw [← prod_range_reflect (fun h => (h : ℝ)-i), ← e]
    have cc : (-1 : ℝ)^i = ∏ _ ∈ range i, (-1 : ℝ) := by simp
    rw [cc,← prod_mul_distrib]
    refine prod_congr rfl fun h hh => ?_
    have lt := mem_range.mp hh
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [prod_div_distrib,top,bot]
  have z : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [div_eq_iff (mul_ne_zero (by exact pow_ne_zero i (by norm_num)) z)]
  have e : (-1 : ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  linear_combination - (i.factorial : ℝ) * ((i+1+i).choose i : ℝ) * e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem proof_H4R1_H1 : H4R1_H1 := by
  unfold H4R1_H1
  intro c l i hi
  change i+1 ≤ l at hi
  induction l, hi using Nat.le_induction with
  | base =>
    rw [range_add_one,erase_insert (notMem_range_self),baseFactor]
    have a := Nat.choose_symm (show i ≤ i+1+i by omega)
    rw [show i+1+i-i = i+1 by omega] at a
    unfold c
    rw [Nat.choose_self, Nat.cast_one,one_mul,show i+1+(i+1) = i+1+i+1 by omega,
      Nat.choose_succ_succ,a]
    push_cast
    ring
  | succ l hl ih =>
    rw [range_add_one,erase_insert_of_ne (by omega),prod_insert (by simp),ih]
    have h : (l : ℝ)-i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (show i < l from hl)))
    have e : c (l+1) (i+1) * (l+1-((i+1 : ℕ) : ℝ)) =
        c l (i+1) * (l+1+((i+1 : ℕ) : ℝ)) := stepC l (i+1)
    rw [Nat.cast_add,Nat.cast_one] at e
    field_simp
    linear_combination -e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem proof_H4R1_H2 : H4R1_H2 := by
  unfold H4R1_H2
  intro c n j k hkj hjn
  have pos (m : ℕ) (hm : k ≤ m) : 0 < c m k := by
    unfold c
    exact mul_pos (by exact_mod_cast Nat.choose_pos hm)
      (by exact_mod_cast Nat.choose_pos (show k ≤ m+k by omega))
  induction n, hjn using Nat.le_induction with
  | base => simp [div_self (pos j hkj).ne']
  | succ n hj ih =>
    rw [prod_Ico_succ_top hj,ih]
    have p := pos n (by omega)
    have q := pos (n+1) (by omega)
    have e : c (n+1) k * (n+1-(k : ℝ)) = c n k * (n+1+(k : ℝ)) := stepC n k
    field_simp
    linear_combination c j k * e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H3.lean (via LTS Wiki)
private theorem altTrace (l : ℕ) (s : ℕ → ℝ)
    (hp : ∀ i < l, 0 ≤ s i) (hm : Antitone s) (h0 : 0 ≤ s 0) :
    0 ≤ ∑ i ∈ range l, (-1 : ℝ)^i * s i ∧
    (∑ i ∈ range l, (-1 : ℝ)^i * s i) ≤ s 0 := by
  induction l generalizing s with
  | zero => simp [h0]
  | succ l ih =>
    cases l with
    | zero => simp [h0]
    | succ l =>
      have t := ih (fun i => s (i+1)) (fun i hi => hp _ (by omega))
        (fun i j h => hm (Nat.add_le_add_right h 1)) (hp 1 (by omega))
      change 0 ≤ ∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1) ∧
          (∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1)) ≤ s 1 at t
      have z : (∑ i ∈ range (l+1+1), (-1 : ℝ)^i * s i) =
          s 0 - (∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1)) := by
        rw [sum_range_succ',sub_eq_add_neg, ← sum_neg_distrib,add_comm]
        simp [pow_succ]
      rw [z]
      exact ⟨sub_nonneg.mpr (t.2.trans (hm (by decide))),sub_le_self _ t.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H3.lean (via LTS Wiki)
private theorem spinNext (l : ℕ) (v : ℕ → ℝ) :
    (∏ i ∈ range l, (X - C (v i))).nextCoeff = -∑ i ∈ range l, v i := by
  induction l with
  | zero => simp [Polynomial.nextCoeff]
  | succ l ih =>
    have h := monic_prod_of_monic (range l) (fun i => X - C (v i))
      (fun i _ => monic_X_sub_C _)
    rw [prod_range_succ, h.nextCoeff_mul (monic_X_sub_C _), ih,
      nextCoeff_X_sub_C,sum_range_succ]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H3.lean (via LTS Wiki)
private theorem proof_H4R1_H3 : H4R1_H3 := by
  intro l M s hp ho hm he
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff,he,spinNext l (fun i => (-1 : ℝ)^i * s i),neg_neg]
  by_cases h : l = 0
  · simp [h]
  obtain ⟨lo,hi⟩ := altTrace l s hp hm (hp 0 (by omega))
  exact ⟨lo,hi.trans ho⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.H4.R1.lean (via LTS Wiki)
private theorem fullDegree (simple :
  ∀ (n l j : ℕ) (x w : ℕ → ℝ) (b : ℝ) (R : ℝ[X]),
      l ≤ n → StrictMono x → (∀ k < n, 0 < w k) → 0 < b → b < 1 →
      R.natDegree + 1 < j →
      (∀ Q : ℝ[X], Q.natDegree < j →
        (∑ k ∈ range n, ((if k < l then (1 : ℝ) else 0) - b) *
          w k * R.eval (x k) * Q.eval (x k)) = 0) →
      ∀ k < n, R.eval (x k) = 0) (N L J : ℕ) (x w : ℕ → ℝ) (b : ℝ)
    (hl : L ≤ N) (hx : StrictMono x) (hw : ∀ a < N, 0 < w a)
    (hb : 0 < b) (hb' : b < 1) (P : ℝ[X]) (hd : P.natDegree < J)
    (hz : P.coeff (J-1) = 0)
    (eq : ∀ Q : ℝ[X], Q.natDegree < J →
      (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - b) *
        w a * P.eval (x a) * Q.eval (x a)) = 0) :
    ∀ a < N, P.eval (x a) = 0 := by
  by_cases h : P = 0
  · simp [h]
  apply simple N L J x w b P hl hx hw hb hb' _ eq
  by_contra! hle
  rw [show J-1 = P.natDegree by omega,coeff_natDegree] at hz
  exact leadingCoeff_ne_zero.mpr h hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.H4.R1.lean (via LTS Wiki)
private theorem unique_eig (simple :
  ∀ (n l j : ℕ) (x w : ℕ → ℝ) (b : ℝ) (R : ℝ[X]),
      l ≤ n → StrictMono x → (∀ k < n, 0 < w k) → 0 < b → b < 1 →
      R.natDegree + 1 < j →
      (∀ Q : ℝ[X], Q.natDegree < j →
        (∑ k ∈ range n, ((if k < l then (1 : ℝ) else 0) - b) *
          w k * R.eval (x k) * Q.eval (x k)) = 0) →
      ∀ k < n, R.eval (x k) = 0) (N L J : ℕ) (x w : ℕ → ℝ) (b : ℝ)
    (hl : L ≤ N) (hx : StrictMono x) (hw : ∀ a < N, 0 < w a)
    (hb : 0 < b) (hb' : b < 1) (P S : ℝ[X]) (hp : P.natDegree < J) (hs : S.natDegree < J)
    (ep : ∀ Q : ℝ[X], Q.natDegree < J →
      (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - b) *
        w a * P.eval (x a) * Q.eval (x a)) = 0)
    (es : ∀ Q : ℝ[X], Q.natDegree < J →
      (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - b) *
        w a * S.eval (x a) * Q.eval (x a)) = 0)
    (hi : ∀ A B : ℝ, (∀ a < N, A * P.eval (x a) = B * S.eval (x a)) →
      A = 0 ∧ B = 0) : False := by
  let A := S.coeff (J-1)
  let B := P.coeff (J-1)
  let R := C A * P - C B * S
  have hr : R.natDegree < J :=
    natDegree_sub_le _ _ |>.trans_lt (max_lt
      (natDegree_C_mul_le _ _ |>.trans_lt hp) (natDegree_C_mul_le _ _ |>.trans_lt hs))
  have hz : R.coeff (J-1) = 0 := by simp [R,A,B,mul_comm]
  have e := fullDegree simple N L J x w b hl hx hw hb hb' R hr hz (by
    intro Q hQ
    refine Eq.trans ?_ (show _ = (0 : ℝ) from
      (congrArg₂ (fun u v : ℝ => A*u - B*v) (ep Q hQ) (es Q hQ)).trans (by ring))
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [R,eval_sub,eval_mul,eval_C]
    ring)
  obtain ⟨_,hB⟩ := hi A B (by
    intro a ha
    simpa [R,sub_eq_zero] using e a ha)
  have f := fullDegree simple N L J x w b hl hx hw hb hb' P hp hB ep
  exact one_ne_zero (hi 1 0 (fun a ha => by simp [f a ha])).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.H4.R1.lean (via LTS Wiki)
private def H4R1H4R1_H1 : Prop :=
  ∀ (n l j : ℕ) (x w : ℕ → ℝ) (b : ℝ) (R : ℝ[X]),
    l ≤ n → StrictMono x → (∀ k < n, 0 < w k) → 0 < b → b < 1 →
    R.natDegree + 1 < j →
    (∀ Q : ℝ[X], Q.natDegree < j →
      (∑ k ∈ range n, ((if k < l then (1 : ℝ) else 0) - b) *
        w k * R.eval (x k) * Q.eval (x k)) = 0) →
    ∀ k < n, R.eval (x k) = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.H4.R1.lean (via LTS Wiki)
private def H4R1H4R1_H2 : Prop :=
  ∀ (m : ℕ) (v : ℝ → ℕ → ℝ),
    (∀ i < m, ContinuousOn (fun t => v t i) (Set.Icc 0 1)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i < m, v t i ≠ 0 ∧ |v t i| ≤ 1) →
    (∀ i < m, 0 ≤ (-1 : ℝ)^i * v 0 i) →
    (∀ i k : ℕ, i < k → k < m → |v 0 k| ≤ |v 0 i|) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i k : ℕ, i < k → k < m →
      (|v t i| = |v t k| ↔ |v 0 i| = |v 0 k|)) →
    ∃ s : ℕ → ℝ, (∀ i < m, 0 ≤ s i) ∧ s 0 ≤ 1 ∧ Antitone s ∧
      ∀ i < m, v 1 i = (-1 : ℝ)^i * s i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.H4.R1.lean (via LTS Wiki)
private def H4R1H4R1_H3 : Prop :=
  let M := fun n j l : ℕ =>
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    (Matrix.of fun i h : Fin l => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1)))
  ∀ (n j l : ℕ) (u : ℕ → ℝ), l ≤ j → j ≤ n →
    (M n j l).charpoly = ∏ i ∈ range l, (X - C (u i)) →
    ∃ v : ℝ → ℕ → ℝ, v 0 0 = 1 ∧ (∀ i < l, v 0 (i+1) = -u i) ∧
      (M (n+1) (j+1) (l+1)).charpoly =
        (∏ i ∈ range (l+1), (X - C (v 1 i))) ∧
      (∀ i < l+1, ContinuousOn (fun t => v t i) (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i < l+1, v t i ≠ 0 ∧ |v t i| ≤ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i k : ℕ, i < k → k < l+1 →
        (|v t i| = 1 ∧ |v t k| = 1 ↔ |v 0 i| = 1 ∧ |v 0 k| = 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ (N L J : ℕ) (x w : ℕ → ℝ) (R : ℕ → ℝ[X]),
          L ≤ N ∧ StrictMono x ∧ (∀ a < N, 0 < w a) ∧
          (∀ i < l+1, |v t i| < 1 → (R i).natDegree < J ∧
            ∀ Q : ℝ[X], Q.natDegree < J →
              (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - (v t i)^2) *
                w a * (R i).eval (x a) * Q.eval (x a)) = 0) ∧
          ∀ i k : ℕ, i < k → k < l+1 → |v t i| < 1 → |v t k| < 1 →
            ∀ A B : ℝ, (∀ a < N, A * (R i).eval (x a) = B * (R k).eval (x a)) →
              A = 0 ∧ B = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/reductions/mo-168131.R1.H4.R1.H4.R1.lean (via LTS Wiki)
private theorem H4R1H4R1_main : H4R1H4R1_H1 → H4R1H4R1_H2 → H4R1H4R1_H3 → H4R1_H4 := by
  intro simple order branches n j l
  let M := fun n j l : ℕ =>
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    (Matrix.of fun i h : Fin l => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1)))
  induction l generalizing n j with
  | zero =>
    intro _ _
    refine ⟨fun _ => 0, by simp, by simp, antitone_const, ?_⟩
    change (M n j 0).charpoly = _
    simp [Matrix.charpoly]
  | succ l ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        intro hlj hjn
        obtain ⟨s,hp,ho,hm,he⟩ := ih n j (by omega) (by omega)
        obtain ⟨v,h0,hs,h1,hc,hb,hu,hpoly⟩ :=
          branches n j l (fun i => (-1 : ℝ)^i * s i) (by omega) (by omega) he
        have unit (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i k : ℕ)
            (hi : i < k) (hk : k < l+1) (h : |v t i| = |v t k|) :
            |v t i| = 1 ∧ |v t k| = 1 := by
          obtain ⟨ne,le⟩ := hb t ht i (by omega)
          rcases le.eq_or_lt with he|hlt
          · exact ⟨he,h.symm.trans he⟩
          obtain ⟨N,L,J,x,w,R,hl,hx,hw,hR,indep⟩ := hpoly t ht
          have lt : (v t i)^2 < 1 := by
            nlinarith [sq_abs (v t i), abs_nonneg (v t i)]
          have hlt' : |v t k| < 1 := h ▸ hlt
          obtain ⟨hp,ep⟩ := hR i (by omega) hlt
          obtain ⟨hq,eq⟩ := hR k hk hlt'
          have sq : (v t k)^2 = (v t i)^2 := by rw [← sq_abs,← h,sq_abs]
          rw [sq] at eq
          exact (unique_eig simple N L J x w ((v t i)^2) hl hx hw (sq_pos_of_ne_zero ne)
            lt (R i) (R k) hp hq ep eq (indep i k hi hk hlt hlt')).elim
        have ties (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i k : ℕ)
            (hi : i < k) (hk : k < l+1) :
            |v t i| = |v t k| ↔ |v 0 i| = |v 0 k| := by
          constructor
          · intro h
            obtain ⟨a,b⟩ := (hu t ht i k hi hk).mp (unit t ht i k hi hk h)
            exact a.trans b.symm
          · intro h
            obtain ⟨a,b⟩ := (hu t ht i k hi hk).mpr (unit 0 (by simp) i k hi hk h)
            exact a.trans b.symm
        have sg (i : ℕ) (hi : i < l+1) : 0 ≤ (-1 : ℝ)^i * v 0 i := by
          cases i with
          | zero => simp [h0]
          | succ i =>
            rw [hs i (by omega),pow_succ]
            have z : (-1 : ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
            nlinarith [congrArg (fun y => y * s i) z,hp i (by omega)]
        have mag (i : ℕ) (hi : i < l) : |v 0 (i+1)| = s i := by
          rw [hs i hi,abs_neg,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg (hp i hi)]
        have dec (i k : ℕ) (hi : i < k) (hk : k < l+1) : |v 0 k| ≤ |v 0 i| := by
          cases i with
          | zero => rw [h0,abs_one]; exact (hb 0 (by simp) k hk).2
          | succ i =>
            cases k with
            | zero => omega
            | succ k =>
              rw [mag k (by omega),mag i (by omega)]
              exact hm (by omega)
        obtain ⟨u,hp',ho',hm',eq⟩ := order (l+1) v hc hb sg dec ties
        refine ⟨u,hp',ho',hm',h1.trans ?_⟩
        exact prod_congr rfl fun i h => by rw [eq i (mem_range.mp h)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem proof_H4R1H4R1_H1 : H4R1H4R1_H1 := by
  intro n l j x w b R _ hx hw hb hb' hd eq
  obtain ⟨c,left,right⟩ : ∃ c : ℝ, (∀ a < l, x a < c) ∧ (∀ a ≥ l, c < x a) := by
    cases l with
    | zero =>
      refine ⟨x 0 - 1,by simp,fun a ha => ?_⟩
      exact lt_of_lt_of_le (by linarith : x 0 - 1 < x 0) (hx.monotone ha)
    | succ l =>
      obtain ⟨c,hl,hr⟩ := exists_between (hx (Nat.lt_succ_self l))
      exact ⟨c,fun a h => (hx.monotone (Nat.le_of_lt_succ h)).trans_lt hl,
        fun a h => hr.trans_le (hx.monotone h)⟩
  let Q := (C c - X) * R
  have q : Q.natDegree < j := by
    have d : (C c - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    unfold Q
    apply natDegree_mul_le.trans_lt
    omega
  let f := fun a => ((if a < l then (1 : ℝ) else 0) - b) * (c - x a) *
    w a * R.eval (x a) ^ 2
  have sign (a : ℕ) : 0 < ((if a < l then (1 : ℝ) else 0) - b) * (c - x a) := by
    split_ifs with h
    · exact mul_pos (sub_pos.mpr hb') (sub_pos.mpr (left a h))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hb) (sub_neg.mpr (right a (le_of_not_gt h)))
  have total : (∑ a ∈ range n, f a) = 0 := by
    refine Eq.trans ?_ (eq Q q)
    refine sum_congr rfl fun a _ => ?_
    simp only [f,Q,eval_mul,eval_sub,eval_C,eval_X]
    ring
  intro a ha
  by_contra hn
  have strict : 0 < ∑ k ∈ range n, f k :=
    sum_pos' (fun k h => mul_nonneg (mul_pos (sign k) (hw k (mem_range.mp h))).le
      (sq_nonneg _)) ⟨a,mem_range.mpr ha,mul_pos (mul_pos (sign a) (hw a ha))
      (sq_pos_of_ne_zero hn)⟩
  exact strict.ne' total

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem keep_sign (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc 0 1))
    (h0 : 0 ≤ f 0) (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) :
    0 ≤ f 1 := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h.le,h0⟩)
  exact hn t ht he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea005ab190545358a814deaaa3209946dc6de41a/proofs/mo-168131.R1.H4.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem proof_H4R1H4R1_H2 : H4R1H4R1_H2 := by
  intro m v hc hb hs hd ht
  have one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  let s := fun i : ℕ => if i < m then |v 1 i| else 0
  have nn (i : ℕ) : 0 ≤ s i := by unfold s; split <;> simp
  refine ⟨s,fun i _ => nn i,?_,?_,?_⟩
  · unfold s
    split
    · exact (hb 1 one _ (by assumption)).2
    exact zero_le_one
  · intro i k h
    by_cases hk : k < m
    · have hi := h.trans_lt hk
      simp only [s,if_pos hk,if_pos hi]
      rcases h.eq_or_lt with rfl|hlt
      · exact le_rfl
      by_cases hz : |v 0 i| = |v 0 k|
      · exact ((ht 1 one i k hlt hk).mpr hz).ge
      apply sub_nonneg.mp
      exact keep_sign (fun t => |v t i| - |v t k|)
        ((hc i hi).abs.sub (hc k hk).abs) (sub_nonneg.mpr (hd i k hlt hk))
        (fun t h => sub_ne_zero.mpr (mt (ht t h i k hlt hk).mp hz))
    rw [show s k = 0 by simp [s,hk]]
    exact nn i
  intro i hi
  have pos := keep_sign (fun t => (-1 : ℝ)^i * v t i)
    (continuousOn_const.mul (hc i hi)) (hs i hi)
    (fun t h => mul_ne_zero (pow_ne_zero _ (by norm_num)) (hb t h i hi).1)
  have he : |v 1 i| = (-1 : ℝ)^i * v 1 i := by
    simpa only [abs_mul,abs_neg_one_pow,one_mul] using abs_of_nonneg pos
  simp only [s,if_pos hi,he,← mul_assoc,← mul_pow]
  simp

private lemma poly_eq_zero_of_eval_zero {m : ℕ} {a : Fin m → ℝ} (ha : Function.Injective a)
    {P : ℝ[X]} (hdeg : P.natDegree < m) (heval : ∀ i : Fin m, P.eval (a i) = 0) : P = 0 := by
  by_contra hP
  have hsub : (Finset.univ.image a).val ≤ P.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨i, _, rfl⟩
    exact (Polynomial.mem_roots hP).mpr (heval i)
  have hcard : m ≤ P.roots.card := by
    have h1 : (Finset.univ.image a).card = m := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_fin]
    calc m = (Finset.univ.image a).val.card := h1.symm
      _ ≤ P.roots.card := Multiset.card_le_card hsub
  have hle : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

private lemma poly_eq_of_eval_eq {m : ℕ} {a : Fin m → ℝ} (ha : Function.Injective a)
    {P Q : ℝ[X]} (hP : P.natDegree < m) (hQ : Q.natDegree < m)
    (heval : ∀ i : Fin m, P.eval (a i) = Q.eval (a i)) : P = Q := by
  apply sub_eq_zero.mp
  apply poly_eq_zero_of_eval_zero ha
  · exact (Polynomial.natDegree_sub_le P Q).trans_lt (max_lt hP hQ)
  · intro i; simp [heval i]

private lemma fract_cauchy {m : ℕ} (a : Fin m → ℝ) (ha : Function.Injective a)
    (z : ℝ) (hz : ∀ i : Fin m, z + a i ≠ 0) :
    (∑ i : Fin m, (2 * a i * ∏ r ∈ univ.erase i, (a r + a i) / (a r - a i)) / (z + a i)) =
      (-1 : ℝ) ^ (m - 1) * (1 - ∏ r : Fin m, (z - a r) / (z + a r)) := by
  cases m with
  | zero => simp
  | succ m =>
    let γ : Fin (m + 1) → ℝ := fun i => ∏ r ∈ univ.erase i, (a r + a i) / (a r - a i)
    let L : ℝ[X] := ∑ i : Fin (m + 1), C (2 * a i * γ i) * ∏ r ∈ univ.erase i, (X + C (a r))
    let P1 : ℝ[X] := ∏ r : Fin (m + 1), (X + C (a r))
    let P2 : ℝ[X] := ∏ r : Fin (m + 1), (X - C (a r))
    let R : ℝ[X] := C ((-1 : ℝ) ^ m) * (P1 - P2)
    have hLdeg : L.natDegree < m + 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i _ => ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      have hd : (∏ r ∈ univ.erase i, (X + C (a r))).natDegree ≤ m := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have h1 : ∀ r ∈ univ.erase i, (X + C (a r)).natDegree ≤ 1 := fun r _ =>
          (Polynomial.natDegree_X_add_C _).le
        calc ∑ r ∈ univ.erase i, (X + C (a r)).natDegree
            ≤ ∑ _ ∈ univ.erase i, (1 : ℕ) :=
              Finset.sum_le_sum (f := fun r => (X + C (a r)).natDegree) (g := fun _ => (1 : ℕ)) h1
          _ = m := by simp
      omega
    have hP1m : P1.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => by
      simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-a r)
    have hP2m : P2.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (a r)
    have hP1d : P1.natDegree = m + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => by
        simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-a r)]
      simp
    have hP2d : P2.natDegree = m + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (a r)]
      simp
    have hRdeg : R.natDegree < m + 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      have hle : (P1 - P2).natDegree ≤ m + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by omega)
      by_cases h0 : P1 - P2 = 0
      · simp [h0]
      refine lt_of_le_of_ne hle fun heq => ?_
      have hlc : (P1 - P2).coeff (m + 1) = 0 := by
        rw [Polynomial.coeff_sub, ← hP1d, Polynomial.coeff_natDegree, hP1m.leadingCoeff,
            hP1d, ← hP2d, Polynomial.coeff_natDegree, hP2m.leadingCoeff, sub_self]
      rw [← heq, Polynomial.coeff_natDegree] at hlc
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc
    have hLR : L = R := by
      apply poly_eq_of_eval_eq (a := fun k => -a k) (fun _ _ h => ha (neg_inj.mp h)) hLdeg hRdeg
      intro k
      have hL : L.eval (-a k) = 2 * a k * ∏ r ∈ univ.erase k, (a r + a k) := by
        simp only [L, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
        rw [Finset.sum_eq_single k]
        · have hprod : γ k * ∏ r ∈ univ.erase k, (-a k + a r) =
              ∏ r ∈ univ.erase k, (a r + a k) := by
            unfold γ
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r hr => ?_
            have hne : a r - a k ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (ha h)
            field_simp [hne]
            ring
          rw [mul_assoc, hprod]
        · intro i _ hik
          have hk : k ∈ univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩
          have hz0 : (∏ r ∈ univ.erase i, (-a k + a r)) = 0 :=
            Finset.prod_eq_zero hk (by ring)
          rw [hz0, mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hR : R.eval (-a k) = 2 * a k * ∏ r ∈ univ.erase k, (a r + a k) := by
        simp only [R, P1, P2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
        have hp1 : (∏ r : Fin (m + 1), (-a k + a r)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by ring)
        rw [hp1, zero_sub, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hp2 : (∏ r ∈ univ.erase k, (-a k - a r)) =
            (-1 : ℝ) ^ m * ∏ r ∈ univ.erase k, (a r + a k) := by
          have hc : (-1 : ℝ) ^ m = ∏ _ ∈ univ.erase k, (-1 : ℝ) := by simp
          rw [hc, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => by ring
        rw [hp2]
        have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; simp
        linear_combination (2 * a k * ∏ r ∈ univ.erase k, (a r + a k)) * hsq
      exact hL.trans hR.symm
    have hP1z : (∏ r : Fin (m + 1), (z + a r)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hz r
    have hev := congrArg (fun p : ℝ[X] => p.eval z) hLR
    simp only [L, R, P1, P2, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X] at hev
    simp only [Nat.add_sub_cancel]
    rw [eq_comm, ← mul_left_inj' hP1z]
    have hlhs : (-1 : ℝ) ^ m * (1 - ∏ r : Fin (m + 1), (z - a r) / (z + a r)) *
        ∏ r : Fin (m + 1), (z + a r) =
        (-1 : ℝ) ^ m * ((∏ r : Fin (m + 1), (z + a r)) - ∏ r : Fin (m + 1), (z - a r)) := by
      rw [Finset.prod_div_distrib]
      field_simp [hP1z]
    rw [hlhs, ← hev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hzi := hz i
    dsimp only [γ]
    field_simp [hzi]

private noncomputable def cJacobi (t : ℝ) (a k : ℕ) : ℝ :=
  (∏ s ∈ range a, (-(2 * t + (k : ℝ)) - (s : ℝ))) /
    (∏ s ∈ (range (a + 1)).erase k, ((s : ℝ) - (k : ℝ)))

private lemma fract_jacobi (t : ℝ) (a : ℕ) (z : ℝ)
    (hz : ∀ k ≤ a, z + 2 * t + (k : ℝ) ≠ 0) :
    (∑ k ∈ range (a + 1), cJacobi t a k / (z + 2 * t + (k : ℝ))) =
      (∏ s ∈ range a, (z - (s : ℝ))) / (∏ s ∈ range (a + 1), (z + 2 * t + (s : ℝ))) := by
  let pts : Fin (a + 1) → ℝ := fun k => -(2 * t + (k.val : ℝ))
  have hpts : Function.Injective pts := by
    intro i j h
    have : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective this)
  let L : ℝ[X] := ∑ k ∈ range (a + 1), C (cJacobi t a k) *
    ∏ s ∈ (range (a + 1)).erase k, (X + C (2 * t + (s : ℝ)))
  let R : ℝ[X] := ∏ s ∈ range a, (X - C (s : ℝ))
  have hLdeg : L.natDegree < a + 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun k hk => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    have hd : (∏ s ∈ (range (a + 1)).erase k, (X + C (2 * t + (s : ℝ)))).natDegree ≤ a := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1 : ∀ s ∈ (range (a + 1)).erase k, (X + C (2 * t + (s : ℝ))).natDegree ≤ 1 := fun s _ =>
        (Polynomial.natDegree_X_add_C _).le
      calc ∑ s ∈ (range (a + 1)).erase k, (X + C (2 * t + (s : ℝ))).natDegree
          ≤ ∑ _ ∈ (range (a + 1)).erase k, (1 : ℕ) :=
            Finset.sum_le_sum (f := fun s : ℕ => (X + C (2 * t + (s : ℝ))).natDegree)
              (g := fun _ => (1 : ℕ)) h1
        _ = a := by simp [Finset.card_erase_of_mem hk]
    omega
  have hRdeg : R.natDegree < a + 1 := by
    have hd : R.natDegree ≤ a := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1 : ∀ s ∈ range a, (X - C (s : ℝ)).natDegree ≤ 1 := fun s _ =>
        (Polynomial.natDegree_X_sub_C _).le
      calc ∑ s ∈ range a, (X - C (s : ℝ)).natDegree
          ≤ ∑ _ ∈ range a, (1 : ℕ) :=
            Finset.sum_le_sum (f := fun s : ℕ => (X - C (s : ℝ)).natDegree)
              (g := fun _ => (1 : ℕ)) h1
        _ = a := by simp
    omega
  have hLR : L = R := by
    apply poly_eq_of_eval_eq hpts hLdeg hRdeg
    intro k
    have hk : k.val ∈ range (a + 1) := Finset.mem_range.mpr k.isLt
    simp only [L, R, pts, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single k.val]
    · unfold cJacobi
      have hden : (∏ s ∈ (range (a + 1)).erase k.val, ((s : ℝ) - (k.val : ℝ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
        have hne : s ≠ k.val := (Finset.mem_erase.mp hs).1
        exact sub_ne_zero.mpr (Nat.cast_injective.ne hne)
      have heq : (∏ s ∈ (range (a + 1)).erase k.val, (-(2 * t + (k.val : ℝ)) + (2 * t + (s : ℝ)))) =
          ∏ s ∈ (range (a + 1)).erase k.val, ((s : ℝ) - (k.val : ℝ)) :=
        Finset.prod_congr rfl fun s _ => by ring
      rw [heq, div_mul_cancel₀ _ hden]
    · intro i hi hik
      have hmem : k.val ∈ (range (a + 1)).erase i := Finset.mem_erase.mpr ⟨hik.symm, hk⟩
      rw [Finset.prod_eq_zero hmem (by ring), mul_zero]
    · intro h; exact (h hk).elim
  have hdenz : (∏ s ∈ range (a + 1), (z + 2 * t + (s : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => hz s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  have hev := congrArg (fun p : ℝ[X] => p.eval z) hLR
  simp only [L, R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X] at hev
  rw [eq_div_iff hdenz, Finset.sum_mul, ← hev]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_prod_erase _ _ hk]
  have hzk := hz k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hrew : (∏ s ∈ (range (a + 1)).erase k, (z + 2 * t + (s : ℝ))) =
      ∏ s ∈ (range (a + 1)).erase k, (z + (2 * t + (s : ℝ))) :=
    Finset.prod_congr rfl fun s _ => by ring
  rw [hrew]
  field_simp [hzk]

private noncomputable def cauchyMat {m : ℕ} (a : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i h => 1 / (a i + a h)

private noncomputable def cauchyGamma {m : ℕ} (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∏ r ∈ univ.erase i, (a r + a i) / (a r - a i)

private lemma cauchyGamma_ne_zero {m : ℕ} {a : Fin m → ℝ} (ha : Function.Injective a)
    (hpos : ∀ i, 0 < a i) (i : Fin m) : cauchyGamma a i ≠ 0 := by
  unfold cauchyGamma
  refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
  have hne : r ≠ i := (Finset.mem_erase.mp hr).1
  exact div_ne_zero (by linarith [hpos r, hpos i]) (sub_ne_zero.mpr (fun h => hne (ha h)))

private lemma cauchyMat_inv_core {m : ℕ} {a : Fin m → ℝ} (ha : Function.Injective a)
    (hpos : ∀ i, 0 < a i) :
    let D := Matrix.diagonal (fun i : Fin m => 2 * a i * cauchyGamma a i)
    cauchyMat a * D * cauchyMat a =
      Matrix.diagonal (fun i : Fin m => (2 * a i * cauchyGamma a i)⁻¹) := by
  intro D
  ext i k
  simp only [Matrix.mul_apply, cauchyMat, D, Matrix.diagonal_apply, Matrix.of_apply]
  have hsum : (∑ h : Fin m, (∑ x : Fin m, 1 / (a i + a x) *
        if x = h then 2 * a x * cauchyGamma a x else 0) * (1 / (a h + a k))) =
      ∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (a h + a k)) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : a i + a h ≠ 0 := by linarith [hpos i, hpos h]
    have h2 : a h + a k ≠ 0 := by linarith [hpos h, hpos k]
    field_simp [h1, h2]
  rw [hsum]
  have hval (z : ℝ) (hz : ∀ h : Fin m, z + a h ≠ 0) :
      (∑ h : Fin m, (2 * a h * cauchyGamma a h) / (z + a h)) =
        (-1 : ℝ) ^ (m - 1) * (1 - ∏ r : Fin m, (z - a r) / (z + a r)) :=
    fract_cauchy a ha z hz
  have hat (j : Fin m) :
      (∑ h : Fin m, (2 * a h * cauchyGamma a h) / (a j + a h)) = (-1 : ℝ) ^ (m - 1) := by
    rw [hval (a j) (fun h => by linarith [hpos j, hpos h])]
    have hp : (∏ r : Fin m, (a j - a r) / (a j + a r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hp, sub_zero, mul_one]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    have hdiff (z : ℝ) (hz : ∀ h : Fin m, z + a h ≠ 0) (hzne : z ≠ a i) :
        (∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (z + a h))) =
          (-1 : ℝ) ^ (m - 1) * (1 / (z + a i)) *
            ∏ r ∈ univ.erase i, (z - a r) / (z + a r) := by
      have h1 : (z - a i) *
          (∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (z + a h))) =
          (∑ h : Fin m, (2 * a h * cauchyGamma a h) / (a i + a h)) -
            (∑ h : Fin m, (2 * a h * cauchyGamma a h) / (z + a h)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        have h1' : a i + a h ≠ 0 := by linarith [hpos i, hpos h]
        have h2' : z + a h ≠ 0 := hz h
        field_simp [h1', h2']
        ring
      rw [hat i, hval z hz] at h1
      have h2 : (z - a i) *
          (∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (z + a h))) =
          (z - a i) * ((-1 : ℝ) ^ (m - 1) * (1 / (z + a i)) *
            ∏ r ∈ univ.erase i, (z - a r) / (z + a r)) := by
        rw [h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hzi := hz i
        field_simp [hzi]
        ring
      exact mul_left_cancel₀ (sub_ne_zero.mpr hzne) h2
    have hcontL : ContinuousAt
        (fun z : ℝ => ∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (z + a h)))
        (a i) := by
      have hOn : ContinuousOn
          (fun z : ℝ => ∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (z + a h)))
          (Set.Ioi 0) :=
        continuousOn_finsetSum _ fun h _ =>
          continuousOn_const.div (continuousOn_const.mul (continuousOn_id.add continuousOn_const))
            (fun z hz => mul_ne_zero (by linarith [hpos i, hpos h])
              (by change z + a h ≠ 0; linarith [Set.mem_Ioi.mp hz, hpos h]))
      exact hOn.continuousAt (isOpen_Ioi.mem_nhds (hpos i))
    have hcontR : ContinuousAt
        (fun z : ℝ => (-1 : ℝ) ^ (m - 1) * (1 / (z + a i)) *
          ∏ r ∈ univ.erase i, (z - a r) / (z + a r)) (a i) := by
      have hOn : ContinuousOn
          (fun z : ℝ => (-1 : ℝ) ^ (m - 1) * (1 / (z + a i)) *
            ∏ r ∈ univ.erase i, (z - a r) / (z + a r)) (Set.Ioi 0) :=
        (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.add continuousOn_const)
          (fun z hz => by change z + a i ≠ 0; linarith [Set.mem_Ioi.mp hz, hpos i]))).mul
          (continuousOn_finsetProd _ fun r _ =>
            (continuousOn_id.sub continuousOn_const).div (continuousOn_id.add continuousOn_const)
              (fun z hz => by change z + a r ≠ 0; linarith [Set.mem_Ioi.mp hz, hpos r]))
      exact hOn.continuousAt (isOpen_Ioi.mem_nhds (hpos i))
    have hev : (fun z : ℝ => ∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (z + a h)))
        =ᶠ[nhdsWithin (a i) {a i}ᶜ]
        (fun z : ℝ => (-1 : ℝ) ^ (m - 1) * (1 / (z + a i)) *
          ∏ r ∈ univ.erase i, (z - a r) / (z + a r)) := by
      have hpos_open : Set.Ioi (0 : ℝ) ∈ nhds (a i) := isOpen_Ioi.mem_nhds (hpos i)
      filter_upwards [nhdsWithin_le_nhds hpos_open, self_mem_nhdsWithin] with z hzpos hzne
      exact hdiff z (fun h => by linarith [Set.mem_Ioi.mp hzpos, hpos h]) hzne
    have hlimL := hcontL.tendsto.mono_left (nhdsWithin_le_nhds (s := {a i}ᶜ))
    have hlimR := hcontR.tendsto.mono_left (nhdsWithin_le_nhds (s := {a i}ᶜ))
    have hEq := tendsto_nhds_unique (hlimL.congr' hev) hlimR
    have hsum_eq : (∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (a h + a i))) =
        ∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (a i + a h)) :=
      Finset.sum_congr rfl fun h _ => by ring
    rw [hsum_eq, hEq]
    have hprod_inv : (-1 : ℝ) ^ (m - 1) * (∏ r ∈ univ.erase i, (a i - a r) / (a i + a r)) =
        (cauchyGamma a i)⁻¹ := by
      unfold cauchyGamma
      rw [← Finset.prod_inv_distrib]
      have hcard : (univ.erase i).card = m - 1 := by simp
      have hc : (-1 : ℝ) ^ (m - 1) = ∏ _ ∈ univ.erase i, (-1 : ℝ) := by simp [hcard]
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : a r - a i ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (ha h)
      have hp : a r + a i ≠ 0 := by linarith [hpos r, hpos i]
      have hp' : a i + a r ≠ 0 := by linarith [hpos r, hpos i]
      field_simp [hne, hp, hp']
      ring
    have h2ai : 2 * a i ≠ 0 := by linarith [hpos i]
    have hgi := cauchyGamma_ne_zero ha hpos i
    rw [show a i + a i = 2 * a i by ring]
    calc (-1 : ℝ) ^ (m - 1) * (1 / (2 * a i)) * ∏ r ∈ univ.erase i, (a i - a r) / (a i + a r)
        = (1 / (2 * a i)) * ((-1 : ℝ) ^ (m - 1) * ∏ r ∈ univ.erase i, (a i - a r) / (a i + a r)) := by ring
      _ = (1 / (2 * a i)) * (cauchyGamma a i)⁻¹ := by rw [hprod_inv]
      _ = (2 * a i * cauchyGamma a i)⁻¹ := by field_simp [h2ai, hgi]
  · simp only [if_neg hik]
    have hne : a k - a i ≠ 0 := sub_ne_zero.mpr fun h => hik (ha h).symm
    have h1 : (a k - a i) *
        (∑ h : Fin m, (2 * a h * cauchyGamma a h) / ((a i + a h) * (a h + a k))) =
        (∑ h : Fin m, (2 * a h * cauchyGamma a h) / (a i + a h)) -
          (∑ h : Fin m, (2 * a h * cauchyGamma a h) / (a k + a h)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1' : a i + a h ≠ 0 := by linarith [hpos i, hpos h]
      have h2' : a k + a h ≠ 0 := by linarith [hpos k, hpos h]
      rw [show a h + a k = a k + a h by ring]
      field_simp [h1', h2']
      ring
    rw [hat i, hat k, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left hne

private lemma cauchyMat_mul_inv {m : ℕ} {a : Fin m → ℝ} (ha : Function.Injective a)
    (hpos : ∀ i, 0 < a i) :
    let D := Matrix.diagonal (fun i : Fin m => 2 * a i * cauchyGamma a i)
    (D * cauchyMat a) * (D * cauchyMat a) = 1 ∧
      cauchyMat a * (D * cauchyMat a * D) = 1 ∧
      (D * cauchyMat a * D) * cauchyMat a = 1 := by
  intro D
  have hcore := cauchyMat_inv_core ha hpos
  have hDD : D * Matrix.diagonal (fun i : Fin m => (2 * a i * cauchyGamma a i)⁻¹) = 1 := by
    ext i k
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (mul_ne_zero (by linarith [hpos i]) (cauchyGamma_ne_zero ha hpos i))
    · rfl
  have hDD' : Matrix.diagonal (fun i : Fin m => (2 * a i * cauchyGamma a i)⁻¹) * D = 1 := by
    ext i k
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (mul_ne_zero (by linarith [hpos i]) (cauchyGamma_ne_zero ha hpos i))
    · rfl
  have hJ2 : (D * cauchyMat a) * (D * cauchyMat a) = 1 := by
    calc (D * cauchyMat a) * (D * cauchyMat a)
        = D * (cauchyMat a * D * cauchyMat a) := by simp [Matrix.mul_assoc]
      _ = D * Matrix.diagonal (fun i : Fin m => (2 * a i * cauchyGamma a i)⁻¹) := by rw [hcore]
      _ = 1 := hDD
  have hR : cauchyMat a * (D * cauchyMat a * D) = 1 := by
    calc cauchyMat a * (D * cauchyMat a * D)
        = (cauchyMat a * D * cauchyMat a) * D := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i : Fin m => (2 * a i * cauchyGamma a i)⁻¹) * D := by rw [hcore]
      _ = 1 := hDD'
  have hL : (D * cauchyMat a * D) * cauchyMat a = 1 := by
    simpa [Matrix.mul_assoc] using hJ2
  exact ⟨hJ2, hR, hL⟩

private lemma cauchy_schur {L m : ℕ} {a : Fin L → ℝ} {b : Fin m → ℝ}
    (hb : Function.Injective b)
    (hapos : ∀ i, 0 < a i) (hbpos : ∀ r, 0 < b r) (hdisj : ∀ i r, a i ≠ b r) :
    let G_AA := cauchyMat a
    let G_BB := cauchyMat b
    let G_AB : Matrix (Fin L) (Fin m) ℝ := Matrix.of fun i r => 1 / (a i + b r)
    let D_B := Matrix.diagonal (fun r : Fin m => 2 * b r * cauchyGamma b r)
    let β : Fin L → ℝ := fun i => ∏ r : Fin m, (b r - a i) / (b r + a i)
    G_AB * (D_B * G_BB * D_B) * G_ABᵀ =
      G_AA - Matrix.diagonal β * G_AA * Matrix.diagonal β := by
  intro G_AA G_BB G_AB D_B β
  cases m with
  | zero =>
    ext i k
    simp [G_AA, G_BB, G_AB, D_B, β, cauchyMat]
  | succ m =>
    have hval (z : ℝ) (hz : ∀ r : Fin (m + 1), z + b r ≠ 0) :
        (∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / (z + b r)) =
          (-1 : ℝ) ^ m * (1 - ∏ r : Fin (m + 1), (z - b r) / (z + b r)) :=
      fract_cauchy b hb z hz
    have hstep1 (i : Fin L) (s : Fin (m + 1)) :
        (∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / ((a i + b r) * (b r + b s))) =
          β i / (b s - a i) := by
      have hne : b s - a i ≠ 0 := sub_ne_zero.mpr (fun h => hdisj i s h.symm)
      have h1 : (b s - a i) *
          (∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / ((a i + b r) * (b r + b s))) =
          (∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / (a i + b r)) -
            (∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / (b s + b r)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1' : a i + b r ≠ 0 := by linarith [hapos i, hbpos r]
        have h2' : b s + b r ≠ 0 := by linarith [hbpos s, hbpos r]
        rw [show b r + b s = b s + b r by ring]
        field_simp [h1', h2']
        ring
      have hat_s : (∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / (b s + b r)) = (-1 : ℝ) ^ m := by
        rw [hval (b s) (fun r => by linarith [hbpos s, hbpos r])]
        have hp : (∏ r : Fin (m + 1), (b s - b r) / (b s + b r)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp)
        rw [hp, sub_zero, mul_one]
      have hat_a : (∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / (a i + b r)) =
          (-1 : ℝ) ^ m + β i := by
        rw [hval (a i) (fun r => by linarith [hapos i, hbpos r])]
        have hprod : (∏ r : Fin (m + 1), (a i - b r) / (a i + b r)) = (-1 : ℝ) ^ (m + 1) * β i := by
          unfold β
          have hc : (-1 : ℝ) ^ (m + 1) = ∏ _ : Fin (m + 1), (-1 : ℝ) := by simp
          rw [hc, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => by ring
        rw [hprod, pow_succ]
        have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; simp
        linear_combination (β i) * hsq
      rw [hat_a, hat_s, add_sub_cancel_left] at h1
      exact eq_div_of_mul_eq hne (by linarith)
    have hβ_ne (i : Fin L) : β i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ =>
        div_ne_zero (sub_ne_zero.mpr (fun h => hdisj i r h.symm)) (by linarith [hapos i, hbpos r])
    have hat_neg_a (i : Fin L) :
        (∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / (b s - a i)) =
          (-1 : ℝ) ^ m + (β i)⁻¹ := by
      have hrew : (∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / (b s - a i)) =
          ∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / (-a i + b s) :=
        Finset.sum_congr rfl fun s _ => by ring
      rw [hrew, hval (-a i) (fun r => by intro h; exact hdisj i r (by linarith))]
      have hprod : (∏ r : Fin (m + 1), (-a i - b r) / (-a i + b r)) =
          (-1 : ℝ) ^ (m + 1) * (β i)⁻¹ := by
        unfold β
        rw [← Finset.prod_inv_distrib]
        have hc : (-1 : ℝ) ^ (m + 1) = ∏ _ : Fin (m + 1), (-1 : ℝ) := by simp
        rw [hc, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        have h1' : b r - a i ≠ 0 := sub_ne_zero.mpr (fun h => hdisj i r h.symm)
        have h1'' : -a i + b r ≠ 0 := fun h => h1' (by linarith)
        have h2' : b r + a i ≠ 0 := by linarith [hapos i, hbpos r]
        field_simp [h1', h1'', h2']
        ring
      rw [hprod, pow_succ]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; simp
      linear_combination ((β i)⁻¹) * hsq
    have hat_a (k : Fin L) :
        (∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / (a k + b s)) =
          (-1 : ℝ) ^ m + β k := by
      rw [hval (a k) (fun r => by linarith [hapos k, hbpos r])]
      have hprod : (∏ r : Fin (m + 1), (a k - b r) / (a k + b r)) = (-1 : ℝ) ^ (m + 1) * β k := by
        unfold β
        have hc : (-1 : ℝ) ^ (m + 1) = ∏ _ : Fin (m + 1), (-1 : ℝ) := by simp
        rw [hc, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => by ring
      rw [hprod, pow_succ]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; simp
      linear_combination (β k) * hsq
    ext i k
    have hM1 (s : Fin (m + 1)) : (G_AB * D_B * G_BB) i s = β i / (b s - a i) := by
      simp only [Matrix.mul_apply, G_AB, D_B, G_BB, cauchyMat, Matrix.diagonal_apply, Matrix.of_apply]
      have hs : (∑ r : Fin (m + 1), (∑ x : Fin (m + 1), 1 / (a i + b x) *
            if x = r then 2 * b x * cauchyGamma b x else 0) * (1 / (b r + b s))) =
          ∑ r : Fin (m + 1), (2 * b r * cauchyGamma b r) / ((a i + b r) * (b r + b s)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h1' : a i + b r ≠ 0 := by linarith [hapos i, hbpos r]
        have h2' : b r + b s ≠ 0 := by linarith [hbpos r, hbpos s]
        field_simp [h1', h2']
      rw [hs, hstep1 i s]
    have hM2 : (G_AB * (D_B * G_BB * D_B) * G_ABᵀ) i k =
        β i * ∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / ((b s - a i) * (b s + a k)) := by
      rw [show G_AB * (D_B * G_BB * D_B) * G_ABᵀ = (G_AB * D_B * G_BB) * (D_B * G_ABᵀ) by
        simp only [Matrix.mul_assoc]]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hM1 s]
      simp only [D_B, Matrix.diagonal_mul, Matrix.transpose_apply, G_AB, Matrix.of_apply]
      have h1' : b s - a i ≠ 0 := sub_ne_zero.mpr (fun h => hdisj i s h.symm)
      have h2' : a k + b s ≠ 0 := by linarith [hapos k, hbpos s]
      have h2'' : b s + a k ≠ 0 := by linarith [hapos k, hbpos s]
      field_simp [h1', h2', h2'']
      ring
    rw [hM2]
    have hsplit : (a i + a k) *
        (∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / ((b s - a i) * (b s + a k))) =
        (∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / (b s - a i)) -
          (∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / (a k + b s)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1' : b s - a i ≠ 0 := sub_ne_zero.mpr (fun h => hdisj i s h.symm)
      have h2' : a k + b s ≠ 0 := by linarith [hapos k, hbpos s]
      rw [show b s + a k = a k + b s by ring]
      field_simp [h1', h2']
      ring
    rw [hat_neg_a i, hat_a k] at hsplit
    have hpos_ik : a i + a k ≠ 0 := by linarith [hapos i, hapos k]
    have hsum_val : (∑ s : Fin (m + 1), (2 * b s * cauchyGamma b s) / ((b s - a i) * (b s + a k))) =
        ((β i)⁻¹ - β k) / (a i + a k) :=
      eq_div_of_mul_eq hpos_ik (by linarith)
    rw [hsum_val]
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, G_AA, cauchyMat,
      Matrix.of_apply]
    have hbi := hβ_ne i
    field_simp [hpos_ik, hbi]

private noncomputable def fullCauchy (n : ℕ) (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  cauchyMat (fun i : Fin (n + 1) => (i.val : ℝ) + t)

private noncomputable def jacobiMat (n : ℕ) (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k => if k.val ≤ i.val then cJacobi t i.val k.val else 0

private lemma jacobiMat_mul_fullCauchy_apply (n : ℕ) (t : ℝ) (ht : 0 < t)
    (a r : Fin (n + 1)) :
    (jacobiMat n t * fullCauchy n t) a r =
      (∏ s ∈ range a.val, ((r.val : ℝ) - (s : ℝ))) /
        (∏ s ∈ range (a.val + 1), ((r.val : ℝ) + 2 * t + (s : ℝ))) := by
  simp only [Matrix.mul_apply, jacobiMat, fullCauchy, cauchyMat, Matrix.of_apply]
  have hrew : (∑ k : Fin (n + 1), (if k.val ≤ a.val then cJacobi t a.val k.val else 0) *
      (1 / (((k.val : ℝ) + t) + ((r.val : ℝ) + t)))) =
      ∑ k ∈ range (a.val + 1), cJacobi t a.val k / ((r.val : ℝ) + 2 * t + (k : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ a.val then cJacobi t a.val k else 0) *
      (1 / (((k : ℝ) + t) + ((r.val : ℝ) + t))))]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt a.isLt))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hka : k ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [if_pos hka]
      ring
    · intro k _ hk
      have hka : ¬ k ≤ a.val := fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [if_neg hka]
  rw [hrew]
  exact fract_jacobi t a.val (r.val : ℝ) (fun k _ => by positivity)

private lemma cJacobi_diag (t : ℝ) (a : ℕ) :
    cJacobi t a a = (∏ s ∈ range a, ((a : ℝ) + 2 * t + (s : ℝ))) / (a.factorial : ℝ) := by
  unfold cJacobi
  have hnum : (∏ s ∈ range a, (-(2 * t + (a : ℝ)) - (s : ℝ))) =
      (-1 : ℝ) ^ a * ∏ s ∈ range a, ((a : ℝ) + 2 * t + (s : ℝ)) := by
    have hc : (-1 : ℝ) ^ a = ∏ _ ∈ range a, (-1 : ℝ) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => by ring
  have hden : (∏ s ∈ (range (a + 1)).erase a, ((s : ℝ) - (a : ℝ))) =
      (-1 : ℝ) ^ a * (a.factorial : ℝ) := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose 0 a)
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod, zero_add a, Nat.choose_self, mul_one] at e
    rw [← Finset.prod_range_reflect (fun h => (h : ℝ) - (a : ℝ)), ← e]
    have hc : (-1 : ℝ) ^ a = ∏ _ ∈ range a, (-1 : ℝ) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h hh => ?_
    have lt := Finset.mem_range.mp hh
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hnum, hden]
  have hf : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hp : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  field_simp [hf, hp]

private lemma jacobiMat_mul_fullCauchy_mul_transpose (n : ℕ) (t : ℝ) (ht : 0 < t) :
    jacobiMat n t * fullCauchy n t * (jacobiMat n t)ᵀ =
      Matrix.diagonal (fun a : Fin (n + 1) => 1 / (2 * (a.val : ℝ) + 2 * t)) := by
  have hupper (a b : Fin (n + 1)) (hab : b.val < a.val) :
      (jacobiMat n t * fullCauchy n t * (jacobiMat n t)ᵀ) a b = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.transpose_apply]
    change (jacobiMat n t * fullCauchy n t) a r *
      (if r.val ≤ b.val then cJacobi t b.val r.val else 0) = 0
    by_cases hrb : r.val ≤ b.val
    · rw [if_pos hrb, jacobiMat_mul_fullCauchy_apply n t ht a r]
      have hmem : r.val ∈ range a.val := Finset.mem_range.mpr (lt_of_le_of_lt hrb hab)
      have hz : (∏ s ∈ range a.val, ((r.val : ℝ) - (s : ℝ))) = 0 :=
        Finset.prod_eq_zero hmem (by ring)
      rw [hz, zero_div, zero_mul]
    · rw [if_neg hrb, mul_zero]
  have hsymm : (jacobiMat n t * fullCauchy n t * (jacobiMat n t)ᵀ)ᵀ =
      jacobiMat n t * fullCauchy n t * (jacobiMat n t)ᵀ := by
    have hG : (fullCauchy n t)ᵀ = fullCauchy n t := by
      ext i k; simp [fullCauchy, cauchyMat, add_comm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]
  ext a b
  rw [Matrix.diagonal_apply]
  rcases lt_trichotomy b.val a.val with hlt | heq | hgt
  · rw [if_neg (fun h => hlt.ne (congrArg Fin.val h).symm)]
    exact hupper a b hlt
  · have hab : a = b := Fin.ext heq.symm
    subst hab
    rw [if_pos rfl, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · rw [Matrix.transpose_apply]
      change (jacobiMat n t * fullCauchy n t) a a *
        (if a.val ≤ a.val then cJacobi t a.val a.val else 0) = 1 / (2 * (a.val : ℝ) + 2 * t)
      rw [if_pos le_rfl, jacobiMat_mul_fullCauchy_apply n t ht a a, cJacobi_diag]
      have htop : (∏ s ∈ range a.val, ((a.val : ℝ) - (s : ℝ))) = (a.val.factorial : ℝ) := by
        have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose 0 a.val)
        rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod, zero_add a.val,
            Nat.choose_self, mul_one] at e
        rw [← Finset.prod_range_reflect (fun s => (a.val : ℝ) - (s : ℝ)), ← e]
        refine Finset.prod_congr rfl fun s hs => ?_
        have hlt := Finset.mem_range.mp hs
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [htop, Finset.prod_range_succ]
      have h1 : (∏ s ∈ range a.val, ((a.val : ℝ) + 2 * t + (s : ℝ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ => by positivity
      have h2 : (a.val.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a.val
      have h3 : (a.val : ℝ) + 2 * t + (a.val : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
    · intro r _ hra
      rw [Matrix.transpose_apply]
      change (jacobiMat n t * fullCauchy n t) a r *
        (if r.val ≤ a.val then cJacobi t a.val r.val else 0) = 0
      by_cases hra' : r.val ≤ a.val
      · have hlt : r.val < a.val := lt_of_le_of_ne hra' (fun h => hra (Fin.ext h))
        rw [if_pos hra', jacobiMat_mul_fullCauchy_apply n t ht a r]
        have hz : (∏ s ∈ range a.val, ((r.val : ℝ) - (s : ℝ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by ring)
        rw [hz, zero_div, zero_mul]
      · rw [if_neg hra', mul_zero]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · rw [if_neg (fun h => hgt.ne (congrArg Fin.val h))]
    have h1 : (jacobiMat n t * fullCauchy n t * (jacobiMat n t)ᵀ) a b =
        (jacobiMat n t * fullCauchy n t * (jacobiMat n t)ᵀ)ᵀ b a := rfl
    rw [h1, hsymm]
    exact hupper b a hgt

private lemma jacobiMat_isUnit (n : ℕ) (t : ℝ) (ht : 0 < t) : IsUnit (jacobiMat n t) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : (jacobiMat n t)ᵀ.BlockTriangular Fin.val := by
    intro i k hik
    rw [Matrix.transpose_apply]
    change (if i.val ≤ k.val then cJacobi t k.val i.val else 0) = 0
    rw [if_neg (by omega)]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  rw [Matrix.transpose_apply]
  change (if i.val ≤ i.val then cJacobi t i.val i.val else 0) ≠ 0
  rw [if_pos le_rfl, cJacobi_diag]
  exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ => by positivity)
    (by exact_mod_cast Nat.factorial_ne_zero i.val)

private lemma fullCauchy_posDef (n : ℕ) (t : ℝ) (ht : 0 < t) : (fullCauchy n t).PosDef := by
  have hP := jacobiMat_isUnit n t ht
  have hPdet : IsUnit (jacobiMat n t).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hD := jacobiMat_mul_fullCauchy_mul_transpose n t ht
  have hL : (jacobiMat n t)⁻¹ * jacobiMat n t = 1 := Matrix.nonsing_inv_mul _ hPdet
  have hR : (jacobiMat n t)ᵀ * ((jacobiMat n t)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  let Dpos := Matrix.diagonal (fun a : Fin (n + 1) => 1 / (2 * (a.val : ℝ) + 2 * t))
  have hGeq : fullCauchy n t = (jacobiMat n t)⁻¹ * Dpos * ((jacobiMat n t)⁻¹)ᵀ := by
    calc fullCauchy n t
        = 1 * fullCauchy n t * 1 := by simp
      _ = ((jacobiMat n t)⁻¹ * jacobiMat n t) * fullCauchy n t *
            ((jacobiMat n t)ᵀ * ((jacobiMat n t)⁻¹)ᵀ) := by rw [hL, hR]
      _ = (jacobiMat n t)⁻¹ * (jacobiMat n t * fullCauchy n t * (jacobiMat n t)ᵀ) *
            ((jacobiMat n t)⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD]
  have hSym : (fullCauchy n t).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i k; simp [fullCauchy, cauchyMat, add_comm]
  refine ⟨hSym, fun x hx => ?_⟩
  let xv : Fin (n + 1) → ℝ := x
  let y : Fin (n + 1) → ℝ := ((jacobiMat n t)⁻¹)ᵀ *ᵥ xv
  have hy_ne : y ≠ 0 := by
    intro hy
    have h1 := congrArg ((jacobiMat n t)ᵀ *ᵥ ·) hy
    simp only [y, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hx (Finsupp.ext fun i => congrFun h1 i)
  have hquad : (x.sum fun i xi => x.sum fun j xj => star xi * fullCauchy n t i j * xj) =
      ∑ a : Fin (n + 1), (1 / (2 * (a.val : ℝ) + 2 * t)) * (y a) ^ 2 := by
    have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * fullCauchy n t i j * xj) =
        dotProduct xv (fullCauchy n t *ᵥ xv) := by
      have hs1 : (x.sum fun i xi => x.sum fun j xj => star xi * fullCauchy n t i j * xj) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), star (x i) * fullCauchy n t i j * x j := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype _ _ (fun _ => by simp)
      rw [hs1]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, xv]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hGeq]
    have h2 : dotProduct xv (((jacobiMat n t)⁻¹ * Dpos * ((jacobiMat n t)⁻¹)ᵀ) *ᵥ xv) =
        dotProduct y (Dpos *ᵥ y) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h2]
    simp only [dotProduct, Dpos, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hquad]
  obtain ⟨a0, ha0⟩ : ∃ a0, y a0 ≠ 0 := Function.ne_iff.mp hy_ne
  exact Finset.sum_pos' (fun a _ => mul_nonneg (by positivity) (sq_nonneg _))
    ⟨a0, Finset.mem_univ a0, mul_pos (by positivity) (sq_pos_of_ne_zero ha0)⟩

private lemma posDef_dotProduct_pos {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < dotProduct v (G *ᵥ v) := by
  let x : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm v
  have hx : x ≠ 0 := by
    intro h; apply hv; ext i
    have := congrFun (congrArg (fun f : Fin m →₀ ℝ => (f : Fin m → ℝ)) h) i
    simpa [x] using this
  have hpos := hG.2 hx
  suffices heq : dotProduct v (G *ᵥ v) = x.sum fun i xi => x.sum fun j xj => star xi * G i j * xj by
    linarith
  have hs1 : (x.sum fun i xi => x.sum fun j xj => star xi * G i j * xj) =
      ∑ i : Fin m, ∑ j : Fin m, star (x i) * G i j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype _ _ (fun _ => by simp)
  rw [hs1]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, x,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma posDef_dotProduct_nonneg {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (v : Fin m → ℝ) : 0 ≤ dotProduct v (G *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (posDef_dotProduct_pos hG hv).le

private lemma posDef_sqrt_exists {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    ∃ S Sinv : Matrix (Fin m) (Fin m) ℝ,
      S.IsHermitian ∧ Sinv.IsHermitian ∧ S * S = G ∧ S * Sinv = 1 ∧ Sinv * S = 1 := by
  have hH := hG.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  have hU1 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU2 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : G = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.spectral_theorem
  have heig_pos : ∀ i, 0 < hH.eigenvalues i := fun i => hG.eigenvalues_pos i
  let S := U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ
  let Sinv := U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i))⁻¹) * Uᵀ
  refine ⟨S, Sinv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Sinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · calc S * S = U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) *
          Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
          congr 2; ext i j
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
          split_ifs with h
          · exact Real.mul_self_sqrt (heig_pos i).le
          · rfl
      _ = G := hspec.symm
  · calc S * Sinv = U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i))⁻¹) * Uᵀ := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) *
          Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i))⁻¹)) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2; ext i j
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (heig_pos i)).ne'
          · rfl
      _ = 1 := by simp [hU1]
  · calc Sinv * S = U * Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i))⁻¹) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i))⁻¹) *
          Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2; ext i j
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (heig_pos i)).ne'
          · rfl
      _ = 1 := by simp [hU1]

private noncomputable def Mfamily (n j l : ℕ) (t : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun i h =>
    (∏ r ∈ (range (l + 1)).erase i.val, ((r : ℝ) + (i.val : ℝ) + 2 * t) / ((r : ℝ) - (i.val : ℝ))) *
    (∏ r ∈ Ico (j + 1) (n + 1), ((r : ℝ) - (i.val : ℝ)) / ((r : ℝ) + (i.val : ℝ) + 2 * t)) *
    (if i.val = 0 ∧ h.val = 0 then 1 else (2 * ((i.val : ℝ) + t)) / ((i.val : ℝ) + (h.val : ℝ) + 2 * t))

private noncomputable def Morig (n j l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  let d := fun i : ℕ =>
    (∏ h ∈ (range l).erase i, ((h : ℝ) + 1 + (i + 1)) / ((h : ℝ) - i)) *
    ∏ h ∈ Ico j n, ((h : ℝ) + 1 - (i + 1)) / ((h : ℝ) + 1 + (i + 1))
  Matrix.of fun i h : Fin l => d i * (2 * ((i.val : ℝ) + 1)) / ((i.val : ℝ) + 1 + (h.val + 1))

private lemma Mfamily_at_one (n j l : ℕ) :
    Mfamily n j l 1 = Morig (n + 1) (j + 1) (l + 1) := by
  ext i h
  simp only [Mfamily, Morig, Matrix.of_apply]
  have h1 : (∏ r ∈ (range (l + 1)).erase i.val,
      ((r : ℝ) + (i.val : ℝ) + 2 * 1) / ((r : ℝ) - (i.val : ℝ))) =
      ∏ r ∈ (range (l + 1)).erase i.val, ((r : ℝ) + 1 + (i.val + 1)) / ((r : ℝ) - i.val) :=
    Finset.prod_congr rfl fun r _ => by ring
  have h2 : (∏ r ∈ Ico (j + 1) (n + 1),
      ((r : ℝ) - (i.val : ℝ)) / ((r : ℝ) + (i.val : ℝ) + 2 * 1)) =
      ∏ r ∈ Ico (j + 1) (n + 1), ((r : ℝ) + 1 - (i.val + 1)) / ((r : ℝ) + 1 + (i.val + 1)) :=
    Finset.prod_congr rfl fun r _ => by ring
  have h3 : (if i.val = 0 ∧ h.val = 0 then (1 : ℝ) else
      (2 * ((i.val : ℝ) + 1)) / ((i.val : ℝ) + (h.val : ℝ) + 2 * 1)) =
      (2 * ((i.val : ℝ) + 1)) / ((i.val : ℝ) + 1 + (h.val + 1)) := by
    split_ifs with h0
    · obtain ⟨hi0, hh0⟩ := h0; simp [hi0, hh0]; norm_num
    · ring
  rw [h1, h2, h3]
  ring

private lemma Mfamily_continuousOn (n j l : ℕ) (i h : Fin (l + 1)) :
    ContinuousOn (fun t : ℝ => Mfamily n j l t i h) (Set.Icc 0 1) := by
  unfold Mfamily
  simp only [Matrix.of_apply]
  refine ((ContinuousOn.mul ?_ ?_).mul ?_)
  · refine continuousOn_finsetProd _ fun r hr => ?_
    refine ContinuousOn.div ?_ continuousOn_const ?_
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    · intro t _
      have hne : r ≠ i.val := (Finset.mem_erase.mp hr).1
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hne)
  · refine continuousOn_finsetProd _ fun r hr => ?_
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    · intro t ht
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith [ht.1, Nat.cast_nonneg (α := ℝ) i.val]
  · split_ifs with h0
    · exact continuousOn_const
    · refine ContinuousOn.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
      intro t ht
      have hpos : 0 < i.val + h.val := by omega
      have hposR : (0 : ℝ) < (i.val : ℝ) + (h.val : ℝ) := by exact_mod_cast hpos
      linarith [ht.1]

private lemma charpoly_neg_prod {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) (u : ℕ → ℝ)
    (h : M.charpoly = ∏ i ∈ range l, (X - C (u i))) :
    (-M).charpoly = ∏ i ∈ range l, (X - C (-u i)) := by
  have h1 : (-M).charpoly = (-1 : ℝ) ^ l • (M.charpoly.comp (-X)) := by
    let φ : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (-X)
    have hcm : (-M).charmatrix = -(φ.mapMatrix M.charmatrix) := by
      ext i k
      simp only [Matrix.charmatrix, Matrix.neg_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, φ,
        Polynomial.coe_compRingHom]
      split_ifs <;> simp [sub_eq_add_neg, add_comm]
    rw [Matrix.charpoly, hcm, Matrix.det_neg, Fintype.card_fin, ← RingHom.map_det φ]
    simp only [Matrix.charpoly, φ, Polynomial.coe_compRingHom, ← Polynomial.C_mul',
      Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
  rw [h1, h]
  have hcomp : (∏ i ∈ range l, (X - C (u i))).comp (-X) = ∏ i ∈ range l, (-X - C (u i)) := by
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hcomp]
  have hc : ((-1 : ℝ) ^ l : ℝ) • (∏ i ∈ range l, (-X - C (u i))) =
      ∏ i ∈ range l, ((-1 : ℝ) • (-X - C (u i))) := by
    rw [← Polynomial.C_mul', Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    have hpow : (-1 : ℝ[X]) ^ l = ∏ _ ∈ range l, (-1 : ℝ[X]) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hc]
  refine Finset.prod_congr rfl fun i _ => by
    simp [C_neg]
    ring

private lemma Mfamily_at_zero_charpoly (n j l : ℕ) (u : ℕ → ℝ)
    (hu : (Morig n j l).charpoly = ∏ i ∈ range l, (X - C (u i))) :
    (Mfamily n j l 0).charpoly = (X - C 1) * ∏ i ∈ range l, (X - C (-u i)) := by
  let e : Fin 1 ⊕ Fin l ≃ Fin (l + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := fun i => Fin.cases (Sum.inl 0) Sum.inr i
      left_inv := fun x => by cases x with | inl a => fin_cases a; rfl | inr b => simp
      right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
  have hsim : (Mfamily n j l 0).charpoly =
      ((Mfamily n j l 0).submatrix e e).charpoly := by
    have := Matrix.charpoly_reindex e.symm (Mfamily n j l 0)
    simpa [Matrix.reindex_apply] using this.symm
  rw [hsim]
  have hblock : (Mfamily n j l 0).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (Matrix.of fun i _ => Mfamily n j l 0 i.succ 0) (-Morig n j l) := by
    ext x y
    cases x with
    | inl a =>
      fin_cases a
      cases y with
      | inl b =>
        fin_cases b
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq,
          e, Equiv.coe_fn_mk, Sum.elim_inl, Mfamily, Matrix.of_apply, Fin.val_zero, Nat.cast_zero,
          and_self, ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero]
        have h1 : (∏ r ∈ (range (l + 1)).erase 0, (r : ℝ) / (r : ℝ)) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_erase.mp hr).1
          exact div_self hr0
        have h2 : (∏ r ∈ Ico (j + 1) (n + 1), (r : ℝ) / (r : ℝ)) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          have hr0 : (r : ℝ) ≠ 0 := by
            have := (Finset.mem_Ico.mp hr).1; exact_mod_cast (show r ≠ 0 by omega)
          exact div_self hr0
        rw [h1, h2, mul_one]
      | inr b =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Mfamily, Matrix.of_apply, Fin.val_zero,
          Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_zero,
          add_zero, mul_zero, zero_div]
    | inr a =>
      cases y with
      | inl b =>
        fin_cases b
        simp [Matrix.submatrix_apply, e]
      | inr b =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
          e, Equiv.coe_fn_mk, Sum.elim_inr, Mfamily, Morig, Matrix.of_apply, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
        have h1 : (∏ r ∈ (range (l + 1)).erase (a.val + 1),
            ((r : ℝ) + ((a.val : ℝ) + 1)) / ((r : ℝ) - ((a.val : ℝ) + 1))) =
            -(∏ h ∈ (range l).erase a.val, ((h : ℝ) + 1 + (a.val + 1)) / ((h : ℝ) - a.val)) := by
          have h0mem : 0 ∈ (range (l + 1)).erase (a.val + 1) :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.mul_prod_erase _ _ h0mem]
          have h0val : ((0 : ℕ) + ((a.val : ℝ) + 1)) / ((0 : ℕ) - ((a.val : ℝ) + 1)) = -1 := by
            have hne : -((a.val : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) a.val]
            simp only [Nat.cast_zero, zero_add, zero_sub]
            exact div_neg_self (by positivity)
          rw [h0val, neg_one_mul]
          congr 1
          refine Finset.prod_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
          · intro r hr
            have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
            have hr1 := Finset.mem_erase.mp (Finset.mem_erase.mp hr).2
            have hrlt := Finset.mem_range.mp hr1.2
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1' : r₁ ≠ 0 := (Finset.mem_erase.mp hr₁).1
            have h2' : r₂ ≠ 0 := (Finset.mem_erase.mp hr₂).1
            omega
          · intro h hh
            have hh' := Finset.mem_erase.mp hh
            refine ⟨h + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
              Finset.mem_range.mpr (by have := Finset.mem_range.mp hh'.2; omega)⟩⟩, by omega⟩
          · intro r hr
            have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
            have hrc : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            rw [hrc]; ring
        have h2 : (∏ r ∈ Ico (j + 1) (n + 1),
            ((r : ℝ) - ((a.val : ℝ) + 1)) / ((r : ℝ) + ((a.val : ℝ) + 1))) =
            ∏ h ∈ Ico j n, ((h : ℝ) + 1 - (a.val + 1)) / ((h : ℝ) + 1 + (a.val + 1)) := by
          refine Finset.prod_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
          · intro r hr
            have := Finset.mem_Ico.mp hr
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1' := (Finset.mem_Ico.mp hr₁).1
            have h2' := (Finset.mem_Ico.mp hr₂).1
            omega
          · intro h hh
            have := Finset.mem_Ico.mp hh
            exact ⟨h + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr
            have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
            rw [Nat.cast_sub hr1]; simp
        have h1' : (∏ r ∈ (range (l + 1)).erase (a.val + 1),
            ((r : ℝ) + ((a.val + 1 : ℕ) : ℝ)) / ((r : ℝ) - ((a.val + 1 : ℕ) : ℝ))) =
            -(∏ h ∈ (range l).erase a.val, ((h : ℝ) + 1 + (a.val + 1)) / ((h : ℝ) - a.val)) := by
          simpa [Nat.cast_add, Nat.cast_one] using h1
        have h2' : (∏ r ∈ Ico (j + 1) (n + 1),
            ((r : ℝ) - ((a.val + 1 : ℕ) : ℝ)) / ((r : ℝ) + ((a.val + 1 : ℕ) : ℝ))) =
            ∏ h ∈ Ico j n, ((h : ℝ) + 1 - (a.val + 1)) / ((h : ℝ) + 1 + (a.val + 1)) := by
          simpa [Nat.cast_add, Nat.cast_one] using h2
        rw [h1', h2']
        push_cast
        ring
  rw [hblock, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_neg_prod _ u hu]
  congr 1
  simp [Matrix.charpoly, Matrix.charmatrix]

private lemma Mfamily_pos_eq (n j l : ℕ) (_hlj : l ≤ j) (hjn : j ≤ n) (t : ℝ) (ht : 0 < t) :
    let a : Fin (l + 1) → ℝ := fun i => (i.val : ℝ) + t
    let b : Fin (n - j) → ℝ := fun r => ((j + 1 + r.val : ℕ) : ℝ) + t
    let D_A := Matrix.diagonal (fun i : Fin (l + 1) => 2 * a i * cauchyGamma a i)
    let β : Fin (l + 1) → ℝ := fun i => ∏ r : Fin (n - j), (b r - a i) / (b r + a i)
    Mfamily n j l t = Matrix.diagonal β * D_A * cauchyMat a := by
  intro a b D_A β
  ext i h
  simp only [Mfamily, Matrix.of_apply, Matrix.mul_assoc, Matrix.diagonal_mul,
    D_A, cauchyMat, Matrix.of_apply]
  have hγ : (∏ r ∈ (range (l + 1)).erase i.val,
      ((r : ℝ) + (i.val : ℝ) + 2 * t) / ((r : ℝ) - (i.val : ℝ))) = cauchyGamma a i := by
    unfold cauchyGamma
    refine Finset.prod_bij (fun r hr => ⟨r, Finset.mem_range.mp (Finset.mem_erase.mp hr).2⟩)
      ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hr).1 (congrArg Fin.val heq),
        Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ heq; exact congrArg Fin.val heq
    · intro r hr
      exact ⟨r.val, Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hr).1 (Fin.ext heq),
        Finset.mem_range.mpr r.isLt⟩, rfl⟩
    · intro r _; simp only [a]; ring
  have hβ : (∏ r ∈ Ico (j + 1) (n + 1),
      ((r : ℝ) - (i.val : ℝ)) / ((r : ℝ) + (i.val : ℝ) + 2 * t)) = β i := by
    unfold β
    refine Finset.prod_bij (fun r hr => ⟨r - (j + 1), by have := Finset.mem_Ico.mp hr; omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_Ico.mp hr₁).1
      have h2 := (Finset.mem_Ico.mp hr₂).1
      have hv := congrArg Fin.val heq
      dsimp at hv; omega
    · intro r _
      exact ⟨j + 1 + r.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · intro r hr
      have h1 : j + 1 + (r - (j + 1)) = r := by have := (Finset.mem_Ico.mp hr).1; omega
      simp only [b, a, h1]; ring
  have hf : (if i.val = 0 ∧ h.val = 0 then (1 : ℝ) else
      (2 * ((i.val : ℝ) + t)) / ((i.val : ℝ) + (h.val : ℝ) + 2 * t)) =
      2 * a i * (1 / (a i + a h)) := by
    split_ifs with h0
    · obtain ⟨hi0, hh0⟩ := h0
      simp only [a, hi0, hh0, Nat.cast_zero, zero_add]
      have ht2 : t + t ≠ 0 := by linarith
      field_simp [ht2]; ring
    · simp only [a]; ring
  rw [hγ, hβ, hf]
  ring

private lemma cauchy_cross_ker_finrank {L m : ℕ} {a : Fin L → ℝ} {b : Fin m → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hapos : ∀ i, 0 < a i) (hbpos : ∀ r, 0 < b r) :
    let G_BA : Matrix (Fin m) (Fin L) ℝ := Matrix.of fun r i => 1 / (b r + a i)
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin G_BA)) = L - min L m := by
  intro G_BA
  have hcol_indep (k : ℕ) (hkL : k ≤ L) (hkm : k ≤ m)
      (c : Fin k → ℝ)
      (hc : ∀ r : Fin k, (∑ i : Fin k, c i / (b ⟨r.val, by omega⟩ + a ⟨i.val, by omega⟩)) = 0) :
      c = 0 := by
    cases k with
    | zero => exact funext fun x => Fin.elim0 x
    | succ k' =>
      let P : ℝ[X] := ∑ i : Fin (k' + 1), C (c i) *
        ∏ s ∈ univ.erase i, (X + C (a ⟨s.val, by omega⟩))
      have hPdeg : P.natDegree < k' + 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun i _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
        have hd : (∏ s ∈ univ.erase i, (X + C (a ⟨s.val, by omega⟩))).natDegree ≤ k' := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          calc ∑ s ∈ univ.erase i, (X + C (a ⟨s.val, by omega⟩)).natDegree
              ≤ ∑ _ ∈ univ.erase i, (1 : ℕ) :=
                Finset.sum_le_sum (f := fun s : Fin (k' + 1) => (X + C (a ⟨s.val, by omega⟩)).natDegree)
                  (g := fun _ => (1 : ℕ)) (fun s _ => (Polynomial.natDegree_X_add_C _).le)
            _ = k' := by simp
        omega
      have hPzero : P = 0 := by
        apply poly_eq_zero_of_eval_zero (a := fun r : Fin (k' + 1) => b ⟨r.val, by omega⟩)
          (fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val (hb h); simpa using this))
          hPdeg
        intro r
        have heval : P.eval (b ⟨r.val, by omega⟩) =
            (∏ s : Fin (k' + 1), (b ⟨r.val, by omega⟩ + a ⟨s.val, by omega⟩)) *
              ∑ i : Fin (k' + 1), c i / (b ⟨r.val, by omega⟩ + a ⟨i.val, by omega⟩) := by
          simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hnz : b ⟨r.val, by omega⟩ + a ⟨i.val, by omega⟩ ≠ 0 :=
            by linarith [hbpos ⟨r.val, by omega⟩, hapos ⟨i.val, by omega⟩]
          field_simp [hnz]
        rw [heval, hc r, mul_zero]
      ext i
      have hpi : P.eval (-a ⟨i.val, by omega⟩) = 0 := by rw [hPzero, Polynomial.eval_zero]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X] at hpi
      rw [Finset.sum_eq_single i] at hpi
      · have hprod_ne : (∏ s ∈ univ.erase i, (-a ⟨i.val, by omega⟩ + a ⟨s.val, by omega⟩)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
          have hne : s ≠ i := (Finset.mem_erase.mp hs).1
          intro h0
          have : a ⟨s.val, by omega⟩ = a ⟨i.val, by omega⟩ := by linarith
          exact hne (Fin.ext (by have := congrArg Fin.val (ha this); simpa using this))
        exact (mul_eq_zero.mp hpi).resolve_right hprod_ne
      · intro j _ hji
        have hmem : i ∈ univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero hmem (by ring), mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin G_BA)) = min L m := by
    have hle : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin G_BA)) ≤ min L m := by
      refine le_min ?_ ?_
      · calc Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin G_BA))
            ≤ Module.finrank ℝ (Fin L → ℝ) := LinearMap.finrank_range_le _
          _ = L := by simp
      · calc Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin G_BA))
            ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
          _ = m := by simp
    have hge : min L m ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin G_BA)) := by
      let k := min L m
      have hkL : k ≤ L := Nat.min_le_left L m
      have hkm : k ≤ m := Nat.min_le_right L m
      let pad : (Fin k → ℝ) →ₗ[ℝ] (Fin L → ℝ) :=
        { toFun := fun c i => if h : i.val < k then c ⟨i.val, h⟩ else 0
          map_add' := fun c₁ c₂ => by ext i; dsimp; split_ifs <;> ring
          map_smul' := fun s c => by ext i; dsimp; split_ifs <;> ring }
      let f : (Fin k → ℝ) →ₗ[ℝ] LinearMap.range (Matrix.mulVecLin G_BA) :=
        (Matrix.mulVecLin G_BA).rangeRestrict.comp pad
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        apply hcol_indep k hkL hkm c
        intro r
        have hr : (G_BA *ᵥ pad c) ⟨r.val, by omega⟩ = 0 :=
          congrFun (congrArg Subtype.val hc) ⟨r.val, by omega⟩
        simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, G_BA,
          Matrix.of_apply] at hr
        rw [← hr]
        symm
        have hflt : (∑ x : Fin L, (1 / (b ⟨r.val, by omega⟩ + a x)) *
            (if h : x.val < k then c ⟨x.val, h⟩ else 0)) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin L => x.val < k),
              (1 / (b ⟨r.val, by omega⟩ + a x)) * (if h : x.val < k then c ⟨x.val, h⟩ else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x.val < k <;> simp [hx]
        rw [hflt]
        refine Finset.sum_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
          (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hkL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun x hx => by
            have hxk : x.val < k := (Finset.mem_filter.mp hx).2
            have hfin : (⟨x.val, lt_of_lt_of_le hxk hkL⟩ : Fin L) = x := rfl
            simp only [dif_pos hxk, hfin]
            ring)
      calc k = Module.finrank ℝ (Fin k → ℝ) := by simp
        _ ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin G_BA)) :=
          LinearMap.finrank_le_finrank_of_injective hf_inj
    exact le_antisymm hle hge
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin G_BA)
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  omega

private noncomputable def Qbasis (n : ℕ) (t : ℝ) (r : ℕ) : ℝ[X] :=
  let sc : ℝ := ((r.factorial : ℝ) * ∏ m ∈ range r, ((m : ℝ) + 2 * t)) /
    ((n.factorial : ℝ) * ∏ m ∈ range n, ((m : ℝ) + 2 * t))
  C sc * ∏ m ∈ Ico (r + 1) (n + 1), (C ((m : ℝ) * ((m : ℝ) + 2 * t)) + X)

private lemma Qbasis_natDegree (n : ℕ) (t : ℝ) (ht : 0 < t) (r : ℕ) (hr : r ≤ n) :
    (Qbasis n t r).natDegree = n - r := by
  unfold Qbasis
  have hsc : (((r.factorial : ℝ) * ∏ m ∈ range r, ((m : ℝ) + 2 * t)) /
      ((n.factorial : ℝ) * ∏ m ∈ range n, ((m : ℝ) + 2 * t))) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
      (Finset.prod_ne_zero_iff.mpr fun m _ => by positivity))
      (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
      (Finset.prod_ne_zero_iff.mpr fun m _ => by positivity))
  rw [Polynomial.natDegree_C_mul hsc]
  have hmon : ∀ m ∈ Ico (r + 1) (n + 1), (C ((m : ℝ) * ((m : ℝ) + 2 * t)) + X).Monic := by
    intro m _
    rw [add_comm]
    simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-((m : ℝ) * ((m : ℝ) + 2 * t)))
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  have hdeg1 : ∀ m ∈ Ico (r + 1) (n + 1), (C ((m : ℝ) * ((m : ℝ) + 2 * t)) + X).natDegree = 1 := by
    intro m _; rw [add_comm]; exact Polynomial.natDegree_X_add_C _
  rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
  omega

private lemma Qbasis_leadingCoeff_ne_zero (n : ℕ) (t : ℝ) (ht : 0 < t) (r : ℕ) (hr : r ≤ n) :
    (Qbasis n t r).leadingCoeff ≠ 0 := by
  unfold Qbasis
  have hsc : (((r.factorial : ℝ) * ∏ m ∈ range r, ((m : ℝ) + 2 * t)) /
      ((n.factorial : ℝ) * ∏ m ∈ range n, ((m : ℝ) + 2 * t))) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
      (Finset.prod_ne_zero_iff.mpr fun m _ => by positivity))
      (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
      (Finset.prod_ne_zero_iff.mpr fun m _ => by positivity))
  have hmon : (∏ m ∈ Ico (r + 1) (n + 1), (C ((m : ℝ) * ((m : ℝ) + 2 * t)) + X)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => by
      rw [add_comm]; simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-((m : ℝ) * ((m : ℝ) + 2 * t)))
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
  exact hsc

private lemma Qbasis_eval_eq (n : ℕ) (t : ℝ) (ht : 0 < t) (k r : Fin (n + 1)) :
    (jacobiMat n t * fullCauchy n t) k r =
      (jacobiMat n t * fullCauchy n t) k ⟨n, Nat.lt_succ_self n⟩ *
        (Qbasis n t r.val).eval (-((k.val : ℝ) * ((k.val : ℝ) + 2 * t))) := by
  have hrle : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
  have key : ∀ d : ℕ, ∀ m : ℕ, m + d = n →
      (∏ s ∈ range k.val, ((m : ℝ) - (s : ℝ))) /
        (∏ s ∈ range (k.val + 1), ((m : ℝ) + 2 * t + (s : ℝ))) =
      ((∏ s ∈ range k.val, ((n : ℝ) - (s : ℝ))) /
        (∏ s ∈ range (k.val + 1), ((n : ℝ) + 2 * t + (s : ℝ)))) *
        (Qbasis n t m).eval (-((k.val : ℝ) * ((k.val : ℝ) + 2 * t))) := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hmn : m = n := by omega
      subst hmn
      unfold Qbasis
      have hsc : (((m.factorial : ℝ) * ∏ i ∈ range m, ((i : ℝ) + 2 * t)) /
          ((m.factorial : ℝ) * ∏ i ∈ range m, ((i : ℝ) + 2 * t))) = 1 :=
        div_self (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m)
          (Finset.prod_ne_zero_iff.mpr fun i _ => by positivity))
      simp [hsc]
    | succ d ih =>
      intro m hm
      have hstep := ih (m + 1) (by omega)
      have hm1 : m + 1 ≤ n := by omega
      have hQstep : (Qbasis n t m).eval (-((k.val : ℝ) * ((k.val : ℝ) + 2 * t))) =
          (Qbasis n t (m + 1)).eval (-((k.val : ℝ) * ((k.val : ℝ) + 2 * t))) *
            ((((m + 1 : ℕ) : ℝ) - (k.val : ℝ)) * (((m + 1 : ℕ) : ℝ) + (k.val : ℝ) + 2 * t)) /
            ((((m + 1 : ℕ) : ℝ)) * ((m : ℝ) + 2 * t)) := by
        unfold Qbasis
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_add, Polynomial.eval_X]
        have hIco : Ico (m + 1) (n + 1) = insert (m + 1) (Ico (m + 2) (n + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Ico (m + 2) (n + 1) := by simp
        rw [hIco, Finset.prod_insert hnotmem]
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hpr : (∏ i ∈ range (m + 1), ((i : ℝ) + 2 * t)) =
            (∏ i ∈ range m, ((i : ℝ) + 2 * t)) * ((m : ℝ) + 2 * t) :=
          Finset.prod_range_succ _ _
        rw [hfac, hpr]
        have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : (m : ℝ) + 2 * t ≠ 0 := by positivity
        have h3 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have h4 : (∏ i ∈ range n, ((i : ℝ) + 2 * t)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
        field_simp [h1, h2, h3, h4]
        ring
      rw [hQstep, mul_div_assoc', ← mul_assoc, ← hstep]
      have hnum : (∏ s ∈ range k.val, ((m : ℝ) - (s : ℝ))) * (((m + 1 : ℕ) : ℝ)) =
          (∏ s ∈ range k.val, (((m + 1 : ℕ) : ℝ) - (s : ℝ))) * (((m + 1 : ℕ) : ℝ) - (k.val : ℝ)) := by
        induction k.val with
        | zero => simp
        | succ kv ihk =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          push_cast at ihk ⊢
          linear_combination ((m : ℝ) - (kv : ℝ)) * ihk
      have hden : (∏ s ∈ range (k.val + 1), (((m + 1 : ℕ) : ℝ) + 2 * t + (s : ℝ))) * ((m : ℝ) + 2 * t) =
          (∏ s ∈ range (k.val + 1), ((m : ℝ) + 2 * t + (s : ℝ))) *
            (((m + 1 : ℕ) : ℝ) + (k.val : ℝ) + 2 * t) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ']
        have hshift : (∏ s ∈ range k.val, (((m + 1 : ℕ) : ℝ) + 2 * t + (s : ℝ))) =
            ∏ s ∈ range k.val, ((m : ℝ) + 2 * t + ((s + 1 : ℕ) : ℝ)) :=
          Finset.prod_congr rfl fun s _ => by push_cast; ring
        rw [hshift]
        simp only [Nat.cast_zero, add_zero]
        ring
      have h1 : (∏ s ∈ range (k.val + 1), ((m : ℝ) + 2 * t + (s : ℝ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ => by positivity
      have h2 : (∏ s ∈ range (k.val + 1), (((m + 1 : ℕ) : ℝ) + 2 * t + (s : ℝ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ => by positivity
      have h3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h4 : (m : ℝ) + 2 * t ≠ 0 := by positivity
      rw [eq_div_iff (mul_ne_zero h3 h4)]
      field_simp [h1, h2]
      have hrearr : (∏ s ∈ range k.val, ((m : ℝ) - (s : ℝ))) * ((m : ℝ) + 2 * t) * ((m + 1 : ℕ) : ℝ) *
            (∏ s ∈ range (k.val + 1), (((m + 1 : ℕ) : ℝ) + 2 * t + (s : ℝ))) =
          ((∏ s ∈ range k.val, ((m : ℝ) - (s : ℝ))) * ((m + 1 : ℕ) : ℝ)) *
            ((∏ s ∈ range (k.val + 1), (((m + 1 : ℕ) : ℝ) + 2 * t + (s : ℝ))) * ((m : ℝ) + 2 * t)) := by ring
      rw [hrearr, hnum, hden]
      ring
  rw [jacobiMat_mul_fullCauchy_apply n t ht k r,
      jacobiMat_mul_fullCauchy_apply n t ht k ⟨n, Nat.lt_succ_self n⟩]
  exact key (n - r.val) r.val (by omega)

private lemma Qbasis_span (n j : ℕ) (hjn : j ≤ n) (t : ℝ) (ht : 0 < t) :
    ∀ Q : ℝ[X], Q.natDegree < n - j →
      ∃ c : Fin (n - j) → ℝ,
        Q = ∑ q : Fin (n - j), C (c q) * Qbasis n t (j + 1 + q.val) := by
  intro Q hQ
  induction hdeg : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    by_cases hQ0 : Q = 0
    · exact ⟨0, by simp [hQ0]⟩
    · have hdlt : d < n - j := by omega
      let q0 : Fin (n - j) := ⟨n - j - 1 - d, by omega⟩
      have hq0_deg : (Qbasis n t (j + 1 + q0.val)).natDegree = d := by
        rw [Qbasis_natDegree n t ht _ (by omega)]
        dsimp [q0]; omega
      have hlc : (Qbasis n t (j + 1 + q0.val)).leadingCoeff ≠ 0 :=
        Qbasis_leadingCoeff_ne_zero n t ht _ (by omega)
      let α : ℝ := Q.leadingCoeff / (Qbasis n t (j + 1 + q0.val)).leadingCoeff
      let Q' : ℝ[X] := Q - C α * Qbasis n t (j + 1 + q0.val)
      have hQ'deg : Q' = 0 ∨ Q'.natDegree < d := by
        by_cases h0 : Q' = 0
        · exact Or.inl h0
        · right
          have hle : Q'.natDegree ≤ d := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
          refine lt_of_le_of_ne hle fun heq => ?_
          have hcd : Q'.coeff d = 0 := by
            simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, α]
            rw [← hdeg, Polynomial.coeff_natDegree, hdeg, ← hq0_deg, Polynomial.coeff_natDegree]
            field_simp [hlc]
            ring
          rw [← heq, Polynomial.coeff_natDegree] at hcd
          exact Polynomial.leadingCoeff_ne_zero.mpr h0 hcd
      rcases hQ'deg with h0 | hlt
      · refine ⟨fun q => if q = q0 then α else 0, ?_⟩
        rw [Finset.sum_eq_single q0]
        · simp only [↓reduceIte]; exact sub_eq_zero.mp h0
        · intro q _ hq; simp [if_neg hq]
        · intro h; exact (h (Finset.mem_univ q0)).elim
      · obtain ⟨c', hc'⟩ := ih Q'.natDegree hlt Q' (hlt.trans hdlt) rfl
        refine ⟨fun q => c' q + if q = q0 then α else 0, ?_⟩
        have hsum : (∑ q : Fin (n - j), C (c' q + if q = q0 then α else 0) *
              Qbasis n t (j + 1 + q.val)) =
            (∑ q : Fin (n - j), C (c' q) * Qbasis n t (j + 1 + q.val)) +
              C α * Qbasis n t (j + 1 + q0.val) := by
          simp_rw [map_add, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single q0]
          · simp
          · intro q _ hq; simp [if_neg hq]
          · intro h; exact (h (Finset.mem_univ q0)).elim
        rw [hsum, ← hc']
        simp [Q']

private lemma Qbasis_linearIndep (n j : ℕ) (hjn : j ≤ n) (t : ℝ) (ht : 0 < t)
    (c : Fin (n - j) → ℝ)
    (hc : (∑ q : Fin (n - j), C (c q) * Qbasis n t (j + 1 + q.val)) = 0) : c = 0 := by
  by_contra hne
  have hex : ∃ q : Fin (n - j), c q ≠ 0 := Function.ne_iff.mp hne
  let s : Finset (Fin (n - j)) := Finset.univ.filter (fun q => c q ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨q, hq⟩ := hex
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
  let qmin := s.min' hs
  have hqmin_mem : qmin ∈ s := Finset.min'_mem s hs
  have hcqmin : c qmin ≠ 0 := (Finset.mem_filter.mp hqmin_mem).2
  let d := n - (j + 1 + qmin.val)
  have hcoeff : (∑ q : Fin (n - j), C (c q) * Qbasis n t (j + 1 + q.val)).coeff d = 0 := by
    rw [hc, Polynomial.coeff_zero]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single qmin] at hcoeff
  · rw [Polynomial.coeff_C_mul] at hcoeff
    have hd : (Qbasis n t (j + 1 + qmin.val)).natDegree = d :=
      Qbasis_natDegree n t ht _ (by omega)
    rw [← hd, Polynomial.coeff_natDegree] at hcoeff
    exact (mul_ne_zero hcqmin (Qbasis_leadingCoeff_ne_zero n t ht _ (by omega))) hcoeff
  · intro q _ hqq
    by_cases hcq : c q = 0
    · simp [hcq]
    · have hq_mem : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcq⟩
      have hle : qmin ≤ q := Finset.min'_le s q hq_mem
      have hlt : qmin.val < q.val := lt_of_le_of_ne hle (fun h => hqq (Fin.ext h).symm)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · simp
      · rw [Qbasis_natDegree n t ht _ (by omega)]; dsimp [d]; omega
  · intro h; exact (h (Finset.mem_univ qmin)).elim

set_option maxHeartbeats 800000 in

private lemma Mfamily_pos_spectral (n j l : ℕ) (hlj : l ≤ j) (hjn : j ≤ n) (t : ℝ) (ht : 0 < t) :
    ∃ μ : Fin (l + 1) → ℝ,
      Antitone μ ∧
      (Mfamily n j l t).charpoly = ∏ k : Fin (l + 1), (X - C (μ k)) ∧
      (∀ k, μ k ≠ 0 ∧ |μ k| ≤ 1) ∧
      (Finset.univ.filter fun k : Fin (l + 1) => |μ k| = 1).card = (l + 1) - min (l + 1) (n - j) ∧
      ∃ (N L J : ℕ) (x w : ℕ → ℝ) (R : Fin (l + 1) → ℝ[X]),
        L ≤ N ∧ StrictMono x ∧ (∀ a < N, 0 < w a) ∧
        (∀ k : Fin (l + 1), |μ k| < 1 → (R k).natDegree < J ∧
          ∀ Q : ℝ[X], Q.natDegree < J →
            (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - (μ k)^2) *
              w a * (R k).eval (x a) * Q.eval (x a)) = 0) ∧
        ∀ i k : Fin (l + 1), i ≠ k → |μ i| < 1 → |μ k| < 1 →
          ∀ A B : ℝ, (∀ a < N, A * (R i).eval (x a) = B * (R k).eval (x a)) →
            A = 0 ∧ B = 0 := by
  let a : Fin (l + 1) → ℝ := fun i => (i.val : ℝ) + t
  let b : Fin (n - j) → ℝ := fun r => ((j + 1 + r.val : ℕ) : ℝ) + t
  have ha_inj : Function.Injective a := fun i₁ i₂ h => by
    have h1 : (i₁.val : ℝ) = (i₂.val : ℝ) := by dsimp [a] at h; linarith
    exact Fin.ext (Nat.cast_injective h1)
  have hb_inj : Function.Injective b := fun r₁ r₂ h =>
    Fin.ext (by
      have h1 : ((j + 1 + r₁.val : ℕ) : ℝ) = ((j + 1 + r₂.val : ℕ) : ℝ) := by dsimp [b] at h; linarith
      have h2 := Nat.cast_injective h1; omega)
  have hapos : ∀ i, 0 < a i := fun i => by dsimp [a]; positivity
  have hbpos : ∀ r, 0 < b r := fun r => by dsimp [b]; positivity
  have hdisj : ∀ i r, a i ≠ b r := by
    intro i r h
    have h1 : (i.val : ℝ) = ((j + 1 + r.val : ℕ) : ℝ) := by dsimp [a, b] at h; linarith
    have h2 := Nat.cast_injective h1; omega
  let G := fullCauchy n t
  let G_AA := cauchyMat a
  let G_BB := cauchyMat b
  let G_AB : Matrix (Fin (l + 1)) (Fin (n - j)) ℝ := Matrix.of fun i r => 1 / (a i + b r)
  let G_BA : Matrix (Fin (n - j)) (Fin (l + 1)) ℝ := G_ABᵀ
  let D_A := Matrix.diagonal (fun i : Fin (l + 1) => 2 * a i * cauchyGamma a i)
  let D_B := Matrix.diagonal (fun r : Fin (n - j) => 2 * b r * cauchyGamma b r)
  let β : Fin (l + 1) → ℝ := fun i => ∏ r : Fin (n - j), (b r - a i) / (b r + a i)
  have hβ_pos : ∀ i, 0 < β i := fun i => Finset.prod_pos fun r _ => by
    refine div_pos ?_ (by linarith [hapos i, hbpos r])
    dsimp [a, b]
    have hlt : i.val < j + 1 + r.val := by omega
    have hltR : (i.val : ℝ) < ((j + 1 + r.val : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have hG_posDef : G.PosDef := fullCauchy_posDef n t ht
  have hG_AA_posDef : G_AA.PosDef := by
    have hsub : G_AA = G.submatrix (fun i : Fin (l + 1) => ⟨i.val, by omega⟩)
        (fun i : Fin (l + 1) => ⟨i.val, by omega⟩) := by
      ext i h; rfl
    rw [hsub]
    exact hG_posDef.submatrix (fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h))
  have hG_BB_posDef : G_BB.PosDef := by
    have hsub : G_BB = G.submatrix (fun r : Fin (n - j) => ⟨j + 1 + r.val, by omega⟩)
        (fun r : Fin (n - j) => ⟨j + 1 + r.val, by omega⟩) := by
      ext r s; rfl
    rw [hsub]
    exact hG_posDef.submatrix (fun r₁ r₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega))
  have hM_eq : Mfamily n j l t = Matrix.diagonal β * D_A * G_AA := Mfamily_pos_eq n j l hlj hjn t ht
  obtain ⟨hJ2, hGA_R, hGA_L⟩ := cauchyMat_mul_inv ha_inj hapos
  obtain ⟨_, hGB_R, hGB_L⟩ := cauchyMat_mul_inv hb_inj hbpos
  have hschur : G_AB * (D_B * G_BB * D_B) * G_ABᵀ =
      G_AA - Matrix.diagonal β * G_AA * Matrix.diagonal β :=
    cauchy_schur hb_inj hapos hbpos hdisj
  obtain ⟨S, Sinv, hSh, hSinvh, hSS, hSSinv, hSinvS⟩ := posDef_sqrt_exists hG_AA_posDef
  have hSt : Sᵀ = S := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSh
  have hSinvt : Sinvᵀ = Sinv := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSinvh
  have hGAAt : G_AAᵀ = G_AA := by ext i h; simp [G_AA, cauchyMat, add_comm]
  let H := S * Mfamily n j l t * Sinv
  have hH_herm : H.IsHermitian := by
    have hH_eq : H = S * Matrix.diagonal β * D_A * S := by
      dsimp only [H]
      calc S * Mfamily n j l t * Sinv
          = S * (Matrix.diagonal β * D_A * G_AA) * Sinv := by rw [hM_eq]
        _ = S * Matrix.diagonal β * D_A * (S * S) * Sinv := by rw [← hSS]; simp only [Matrix.mul_assoc]
        _ = S * Matrix.diagonal β * D_A * S * (S * Sinv) := by simp only [Matrix.mul_assoc]
        _ = S * Matrix.diagonal β * D_A * S := by rw [hSSinv, Matrix.mul_one]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH_eq]
    have hdiag_comm : D_A * Matrix.diagonal β = Matrix.diagonal β * D_A := by
      ext i k
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.diagonal_apply]
      split_ifs <;> ring
    have hDAt : D_Aᵀ = D_A := Matrix.diagonal_transpose _
    simp only [Matrix.transpose_mul, hSt, hDAt, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D_A, hdiag_comm, Matrix.mul_assoc]
  have hH_char : H.charpoly = (Mfamily n j l t).charpoly := by
    dsimp only [H]
    calc (S * Mfamily n j l t * Sinv).charpoly
        = (S * (Mfamily n j l t * Sinv)).charpoly := by rw [Matrix.mul_assoc]
      _ = (Mfamily n j l t * Sinv * S).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (Mfamily n j l t).charpoly := by rw [Matrix.mul_assoc, hSinvS, Matrix.mul_one]
  let eqvCard : Fin (l + 1) ≃ Fin (Fintype.card (Fin (l + 1))) := finCongr (Fintype.card_fin (l + 1)).symm
  let μ : Fin (l + 1) → ℝ := fun k => hH_herm.eigenvalues₀ (eqvCard k)
  let eqv : Fin (l + 1) ≃ Fin (l + 1) :=
    eqvCard.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (l + 1)))))
  have hμ_eq : ∀ k, hH_herm.eigenvalues (eqv k) = μ k := fun k => by
    simp [Matrix.IsHermitian.eigenvalues, μ, eqv]
  let uvec : Fin (l + 1) → (Fin (l + 1) → ℝ) := fun k => ⇑(hH_herm.eigenvectorBasis (eqv k))
  let wvec : Fin (l + 1) → (Fin (l + 1) → ℝ) := fun k => Sinv *ᵥ uvec k
  let yvec : Fin (l + 1) → (Fin (l + 1) → ℝ) := fun k => Matrix.diagonal (fun i => (β i)⁻¹) *ᵥ wvec k
  have hDβ_inv : Matrix.diagonal β * Matrix.diagonal (fun i => (β i)⁻¹) = 1 := by
    ext i k; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hβ_pos i).ne'
    · rfl
  have hDβ_inv' : Matrix.diagonal (fun i => (β i)⁻¹) * Matrix.diagonal β = 1 := by
    ext i k; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hβ_pos i).ne'
    · rfl
  have hM_w : ∀ k, Mfamily n j l t *ᵥ wvec k = μ k • wvec k := by
    intro k
    have hHu : H *ᵥ uvec k = μ k • uvec k := by
      simpa [uvec, hμ_eq k] using hH_herm.mulVec_eigenvectorBasis (eqv k)
    calc Mfamily n j l t *ᵥ wvec k
        = ((Sinv * S) * Mfamily n j l t * Sinv) *ᵥ uvec k := by
          rw [hSinvS, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      _ = Sinv *ᵥ (H *ᵥ uvec k) := by
          rw [Matrix.mulVec_mulVec]; simp only [H, Matrix.mul_assoc]
      _ = Sinv *ᵥ (μ k • uvec k) := by rw [hHu]
      _ = μ k • wvec k := by rw [Matrix.mulVec_smul]
  have hy_ne : ∀ k, yvec k ≠ 0 := by
    intro k hy
    have h1 := congrArg (fun v => S *ᵥ (Matrix.diagonal β *ᵥ v)) hy
    dsimp only [yvec, wvec] at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
      Matrix.mulVec_zero] at h1
    have hmat_id : S * Matrix.diagonal β * Matrix.diagonal (fun i => (β i)⁻¹) * Sinv = 1 := by
      rw [Matrix.mul_assoc S, hDβ_inv, Matrix.mul_one, hSSinv]
    rw [hmat_id, Matrix.one_mulVec] at h1
    have hu_norm := hH_herm.eigenvectorBasis.orthonormal.1 (eqv k)
    have hu_zero : hH_herm.eigenvectorBasis (eqv k) = 0 := by
      ext i; exact congrFun h1 i
    rw [hu_zero, norm_zero] at hu_norm
    norm_num at hu_norm
  have hM2_y : ∀ k, (Matrix.diagonal β * G_AA * Matrix.diagonal β) *ᵥ yvec k =
      ((μ k) ^ 2) • (G_AA *ᵥ yvec k) := by
    intro k
    have hMw2 : (Mfamily n j l t * Mfamily n j l t) *ᵥ wvec k = ((μ k) ^ 2) • wvec k := by
      rw [← Matrix.mulVec_mulVec, hM_w k, Matrix.mulVec_smul, hM_w k, smul_smul, sq]
    have hBy : Matrix.diagonal β *ᵥ yvec k = wvec k := by
      dsimp only [yvec]; rw [Matrix.mulVec_mulVec, hDβ_inv, Matrix.one_mulVec]
    have hmat : G_AA * Matrix.diagonal (fun i => (β i)⁻¹) * (Mfamily n j l t * Mfamily n j l t) *
        Matrix.diagonal β = Matrix.diagonal β * G_AA * Matrix.diagonal β := by
      rw [hM_eq]
      have hc1 : Matrix.diagonal β * D_A = D_A * Matrix.diagonal β := by
        ext i r
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
          Matrix.diagonal_apply]
        split_ifs <;> ring
      calc G_AA * Matrix.diagonal (fun i => (β i)⁻¹) *
            (Matrix.diagonal β * D_A * G_AA * (Matrix.diagonal β * D_A * G_AA)) * Matrix.diagonal β
          = G_AA * (Matrix.diagonal (fun i => (β i)⁻¹) * Matrix.diagonal β) *
            D_A * G_AA * Matrix.diagonal β * D_A * G_AA * Matrix.diagonal β := by
            simp only [Matrix.mul_assoc]
        _ = (G_AA * D_A * G_AA) * (Matrix.diagonal β * D_A) * G_AA * Matrix.diagonal β := by
            rw [hDβ_inv', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (G_AA * D_A * G_AA * D_A) * (Matrix.diagonal β * G_AA * Matrix.diagonal β) := by
            rw [hc1]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal β * G_AA * Matrix.diagonal β := by
            have h1 : G_AA * D_A * G_AA * D_A = 1 := by
              simpa only [Matrix.mul_assoc] using hGA_R
            rw [h1, Matrix.one_mul]
    calc (Matrix.diagonal β * G_AA * Matrix.diagonal β) *ᵥ yvec k
        = (G_AA * Matrix.diagonal (fun i => (β i)⁻¹) * (Mfamily n j l t * Mfamily n j l t) *
            Matrix.diagonal β) *ᵥ yvec k := by rw [hmat]
      _ = G_AA *ᵥ (Matrix.diagonal (fun i => (β i)⁻¹) *ᵥ
            ((Mfamily n j l t * Mfamily n j l t) *ᵥ wvec k)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBy]
      _ = ((μ k) ^ 2) • (G_AA *ᵥ yvec k) := by
          rw [hMw2, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hGB_inv_posDef : (D_B * G_BB * D_B).PosDef := by
    have hD_sym : D_Bᵀ = D_B := Matrix.diagonal_transpose _
    have hGB_sym : G_BBᵀ = G_BB := by ext r s; simp [G_BB, cauchyMat, add_comm]
    have hSym : (D_B * G_BB * D_B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.transpose_mul, hD_sym, hGB_sym, Matrix.mul_assoc]
    refine ⟨hSym, fun x hx => ?_⟩
    let xv : Fin (n - j) → ℝ := x
    let v : Fin (n - j) → ℝ := D_B *ᵥ xv
    have hv_ne : v ≠ 0 := by
      intro hv
      apply hx
      ext r
      have hr := congrFun hv r
      simp only [v, D_B, Matrix.mulVec_diagonal, Pi.zero_apply] at hr
      have hne : 2 * b r * cauchyGamma b r ≠ 0 :=
        mul_ne_zero (by linarith [hbpos r]) (cauchyGamma_ne_zero hb_inj hbpos r)
      exact (mul_eq_zero.mp hr).resolve_left hne
    have hq : (x.sum fun r xr => x.sum fun s xs => star xr * (D_B * G_BB * D_B) r s * xs) =
        dotProduct v (G_BB *ᵥ v) := by
      have hs1 : (x.sum fun r xr => x.sum fun s xs => star xr * (D_B * G_BB * D_B) r s * xs) =
          ∑ r : Fin (n - j), ∑ s : Fin (n - j), star (x r) * (D_B * G_BB * D_B) r s * x s := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun r _ => Finsupp.sum_fintype _ _ (fun _ => by simp)
      rw [hs1]
      have h1 : (∑ r : Fin (n - j), ∑ s : Fin (n - j), star (x r) * (D_B * G_BB * D_B) r s * x s) =
          dotProduct xv ((D_B * G_BB * D_B) *ᵥ xv) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, xv]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hD_sym, ← Matrix.mulVec_mulVec]
    rw [hq]
    exact posDef_dotProduct_pos hG_BB_posDef hv_ne
  have hschur_y : ∀ k, (1 - (μ k) ^ 2) * dotProduct (yvec k) (G_AA *ᵥ yvec k) =
      dotProduct (G_BA *ᵥ yvec k) ((D_B * G_BB * D_B) *ᵥ (G_BA *ᵥ yvec k)) := by
    intro k
    have h1 : (G_AB * (D_B * G_BB * D_B) * G_BA) *ᵥ yvec k =
        (1 - (μ k) ^ 2) • (G_AA *ᵥ yvec k) := by
      rw [show G_BA = G_ABᵀ from rfl, hschur, Matrix.sub_mulVec, hM2_y k, sub_smul, one_smul]
    calc (1 - (μ k) ^ 2) * dotProduct (yvec k) (G_AA *ᵥ yvec k)
        = dotProduct (yvec k) ((1 - (μ k) ^ 2) • (G_AA *ᵥ yvec k)) := by rw [dotProduct_smul, smul_eq_mul]
      _ = dotProduct (yvec k) ((G_AB * (D_B * G_BB * D_B) * G_BA) *ᵥ yvec k) := by rw [h1]
      _ = dotProduct (G_BA *ᵥ yvec k) ((D_B * G_BB * D_B) *ᵥ (G_BA *ᵥ yvec k)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hμ_bounds : ∀ k, μ k ≠ 0 ∧ |μ k| ≤ 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · intro h0
      have hw0 := hM_w k
      rw [h0, zero_smul] at hw0
      have h1 := congrArg (fun v => (D_A * G_AA) *ᵥ (Matrix.diagonal (fun i => (β i)⁻¹) *ᵥ v)) hw0
      rw [hM_eq, Matrix.mulVec_zero, Matrix.mulVec_zero] at h1
      have hmat : (D_A * G_AA * Matrix.diagonal (fun i => (β i)⁻¹)) *
          (Matrix.diagonal β * D_A * G_AA) = 1 := by
        calc (D_A * G_AA * Matrix.diagonal (fun i => (β i)⁻¹)) * (Matrix.diagonal β * D_A * G_AA)
            = D_A * G_AA * (Matrix.diagonal (fun i => (β i)⁻¹) * Matrix.diagonal β) * D_A * G_AA := by
              simp only [Matrix.mul_assoc]
          _ = (D_A * G_AA) * (D_A * G_AA) := by rw [hDβ_inv', Matrix.mul_one, Matrix.mul_assoc]
          _ = 1 := hJ2
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] at h1
      have hy0 : yvec k = 0 := by dsimp only [yvec]; rw [h1, Matrix.mulVec_zero]
      exact hy_ne k hy0
    · have hpos := posDef_dotProduct_pos hG_AA_posDef (hy_ne k)
      have hnn := posDef_dotProduct_nonneg hGB_inv_posDef (G_BA *ᵥ yvec k)
      rw [← hschur_y k] at hnn
      have hsq : (μ k) ^ 2 ≤ 1 := by nlinarith
      exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  have hunit_iff : ∀ k, |μ k| = 1 ↔ G_BA *ᵥ yvec k = 0 := by
    intro k
    have hpos := posDef_dotProduct_pos hG_AA_posDef (hy_ne k)
    constructor
    · intro h1
      have hsq : (μ k) ^ 2 = 1 := by rw [← sq_abs, h1, one_pow]
      have hz := hschur_y k
      rw [hsq, sub_self, zero_mul] at hz
      by_contra hne
      exact (posDef_dotProduct_pos hGB_inv_posDef hne).ne hz
    · intro h0
      have hz := hschur_y k
      rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hz
      have hsq : (μ k) ^ 2 = 1 := by nlinarith
      have hle : 0 ≤ |μ k| := abs_nonneg _
      nlinarith [sq_abs (μ k)]
  have hy_linIndep : LinearIndependent ℝ yvec := by
    have hu_li : LinearIndependent ℝ uvec := by
      have h1 := hH_herm.eigenvectorBasis.toBasis.linearIndependent
      have h2 := h1.map' (WithLp.linearEquiv 2 ℝ (Fin (l + 1) → ℝ)).toLinearMap (LinearEquiv.ker _)
      exact h2.comp eqv eqv.injective
    have hA_inj : Function.Injective (Matrix.mulVecLin (Matrix.diagonal (fun i => (β i)⁻¹) * Sinv)) := by
      intro v₁ v₂ h
      have h' := congrArg (fun v => S *ᵥ (Matrix.diagonal β *ᵥ v)) h
      simp only [Matrix.mulVecLin_apply] at h'
      have hsimp (v : Fin (l + 1) → ℝ) :
          S *ᵥ (Matrix.diagonal β *ᵥ ((Matrix.diagonal (fun i => (β i)⁻¹) * Sinv) *ᵥ v)) = v := by
        have hmat_id : S * Matrix.diagonal β * (Matrix.diagonal (fun i => (β i)⁻¹) * Sinv) = 1 := by
          calc S * Matrix.diagonal β * (Matrix.diagonal (fun i => (β i)⁻¹) * Sinv)
              = S * (Matrix.diagonal β * Matrix.diagonal (fun i => (β i)⁻¹)) * Sinv := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hDβ_inv, Matrix.mul_one, hSSinv]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat_id, Matrix.one_mulVec]
      rwa [hsimp v₁, hsimp v₂] at h'
    have hy_eq : yvec = fun k => (Matrix.mulVecLin (Matrix.diagonal (fun i => (β i)⁻¹) * Sinv)) (uvec k) := by
      ext k i
      simp only [yvec, wvec, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [hy_eq]
    exact hu_li.map' _ (LinearMap.ker_eq_bot.mpr hA_inj)
  have hy_span : Submodule.span ℝ (Set.range yvec) = ⊤ :=
    hy_linIndep.span_eq_top_of_card_eq_finrank (by simp)
  have hker_eq : LinearMap.ker (Matrix.mulVecLin G_BA) =
      Submodule.span ℝ (yvec '' {k : Fin (l + 1) | |μ k| = 1}) := by
    apply le_antisymm
    · intro v hv
      let bY := Module.Basis.mk hy_linIndep hy_span.ge
      let c : Fin (l + 1) → ℝ := fun k => bY.repr v k
      have hv_eq : v = ∑ k, c k • yvec k := by
        simpa [bY, c] using (bY.sum_repr v).symm
      rw [hv_eq] at hv ⊢
      have hMv : (Matrix.diagonal β * G_AA * Matrix.diagonal β) *ᵥ (∑ k, c k • yvec k) =
          G_AA *ᵥ (∑ k, c k • yvec k) := by
        have h1 : (G_AA - Matrix.diagonal β * G_AA * Matrix.diagonal β) *ᵥ (∑ k, c k • yvec k) = 0 := by
          rw [← hschur, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change G_AB *ᵥ ((D_B * G_BB * D_B) *ᵥ (G_BA *ᵥ (∑ k, c k • yvec k))) = 0
          have hv0 : G_BA *ᵥ (∑ k, c k • yvec k) = 0 := LinearMap.mem_ker.mp hv
          rw [hv0, Matrix.mulVec_zero, Matrix.mulVec_zero]
        rw [Matrix.sub_mulVec, sub_eq_zero] at h1
        exact h1.symm
      have hsum_eq : (∑ k, (c k * (1 - (μ k) ^ 2)) • yvec k) = 0 := by
        have h2 : G_AA *ᵥ (∑ k, (c k * (1 - (μ k) ^ 2)) • yvec k) = 0 := by
          simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, mul_sub, mul_one, sub_smul,
            Finset.sum_sub_distrib, mul_smul, ← hM2_y, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
          exact sub_eq_zero.mpr hMv.symm
        have h3 := congrArg ((D_A * G_AA * D_A) *ᵥ ·) h2
        rw [Matrix.mulVec_mulVec, hGA_L, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
        exact h3
      have hc0 : ∀ k, c k * (1 - (μ k) ^ 2) = 0 :=
        Fintype.linearIndependent_iff.mp hy_linIndep _ hsum_eq
      have hv_split : (∑ k, c k • yvec k) =
          ∑ k ∈ Finset.univ.filter (fun k => |μ k| = 1), c k • yvec k := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin (l + 1) => |μ k| = 1) Finset.univ)]
        intro k _ hnk
        have hne1 : |μ k| ≠ 1 := fun h => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        have h1m : 1 - (μ k) ^ 2 ≠ 0 := by
          intro h0
          have : |μ k| = 1 := by nlinarith [sq_abs (μ k), abs_nonneg (μ k)]
          exact hne1 this
        have hck : c k = 0 := (mul_eq_zero.mp (hc0 k)).resolve_right h1m
        simp [hck]
      rw [hv_split]
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact LinearMap.mem_ker.mpr ((hunit_iff k).mp hk)
  have hunit_card : (Finset.univ.filter fun k : Fin (l + 1) => |μ k| = 1).card =
      (l + 1) - min (l + 1) (n - j) := by
    have hker_dim := cauchy_cross_ker_finrank ha_inj hb_inj hapos hbpos
    dsimp only at hker_dim
    have hGBA_def : G_BA = Matrix.of fun r i => 1 / (b r + a i) := by
      ext r i; simp [G_BA, G_AB, add_comm]
    rw [← hGBA_def, hker_eq] at hker_dim
    let Sset : Set (Fin (l + 1)) := {k | |μ k| = 1}
    have hli_sub : LinearIndependent ℝ (fun k : Sset => yvec k.val) :=
      hy_linIndep.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun k : Sset => yvec k.val) = yvec '' Sset := Set.image_eq_range _ _ |>.symm
    have hdim : Module.finrank ℝ (Submodule.span ℝ (yvec '' Sset)) = Fintype.card Sset := by
      rw [← hrange, finrank_span_eq_card hli_sub]
    have hcard_eq : Fintype.card Sset = (Finset.univ.filter fun k : Fin (l + 1) => |μ k| = 1).card := by
      rw [Fintype.card_subtype]; rfl
    change Module.finrank ℝ (Submodule.span ℝ (yvec '' Sset)) = _ at hker_dim
    rw [hdim, hcard_eq] at hker_dim
    exact hker_dim

  let N := n + 1
  let L := n - l
  let J := n - j
  let x : ℕ → ℝ := fun idx =>
    if idx ≤ n then -(((n - idx : ℕ) : ℝ) * (((n - idx : ℕ) : ℝ) + 2 * t))
    else ((idx - n : ℕ) : ℝ)
  have hx_mono : StrictMono x := by
    intro idx₁ idx₂ hlt
    dsimp [x]
    split_ifs with h1 h2 h2
    · have hlt' : n - idx₂ < n - idx₁ := by omega
      have hltR : ((n - idx₂ : ℕ) : ℝ) < ((n - idx₁ : ℕ) : ℝ) := by exact_mod_cast hlt'
      have hnn : (0 : ℝ) ≤ ((n - idx₂ : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hpos : (0 : ℝ) < ((idx₂ - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < idx₂ - n by omega)
      have hnn : (0 : ℝ) ≤ ((n - idx₁ : ℕ) : ℝ) * (((n - idx₁ : ℕ) : ℝ) + 2 * t) := by positivity
      linarith
    · omega
    · exact_mod_cast (show idx₁ - n < idx₂ - n by omega)
  let Φn : ℕ → ℝ := fun k =>
    (∏ s ∈ range k, ((n : ℝ) - (s : ℝ))) / (∏ s ∈ range (k + 1), ((n : ℝ) + 2 * t + (s : ℝ)))
  have hΦn_pos : ∀ k ≤ n, 0 < Φn k := fun k hk => by
    unfold Φn
    refine div_pos (Finset.prod_pos fun s hs => ?_) (Finset.prod_pos fun s _ => by positivity)
    have hlt : s < n := lt_of_lt_of_le (Finset.mem_range.mp hs) hk
    have : (s : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    linarith
  let w : ℕ → ℝ := fun idx =>
    (2 * ((n - idx : ℕ) : ℝ) + 2 * t) * (Φn (n - idx)) ^ 2
  have hw_pos : ∀ idx < N, 0 < w idx := fun idx hidx => by
    dsimp [w]
    exact mul_pos (by positivity) (sq_pos_of_pos (hΦn_pos (n - idx) (by omega)))
  let zvec : Fin (l + 1) → (Fin (n - j) → ℝ) := fun k => (D_B * G_BB * D_B) *ᵥ (G_BA *ᵥ yvec k)
  let R : Fin (l + 1) → ℝ[X] := fun k =>
    ∑ q : Fin (n - j), C (zvec k q) * Qbasis n t (j + 1 + q.val)

  let P := jacobiMat n t
  let Wdiag : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (fun k : Fin (n + 1) => 2 * (k.val : ℝ) + 2 * t)
  have hPG_fact : G = (P * G)ᵀ * Wdiag * (P * G) := by
    have h1 : P * G * Pᵀ * Wdiag = 1 := by
      rw [jacobiMat_mul_fullCauchy_mul_transpose n t ht]
      ext i k
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · have hpos : 2 * (i.val : ℝ) + 2 * t ≠ 0 := by positivity
        field_simp [hpos]
      · rfl
    have h2 : P * (G * Pᵀ * Wdiag) = 1 := by simpa only [Matrix.mul_assoc] using h1
    obtain ⟨uP, huP⟩ := jacobiMat_isUnit n t ht
    have h3 : (G * Pᵀ * Wdiag) * P = 1 := by
      have huP' : (uP : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = P := huP
      have hu_inv : (uP⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
          (uP : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by exact_mod_cast uP.inv_mul
      have hinv : G * Pᵀ * Wdiag = (uP⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
        calc G * Pᵀ * Wdiag
            = (uP⁻¹ : Matrix _ _ _) * (P * (G * Pᵀ * Wdiag)) := by
              rw [← Matrix.mul_assoc, ← huP', hu_inv, Matrix.one_mul]
          _ = (uP⁻¹ : Matrix _ _ _) := by rw [h2, Matrix.mul_one]
      rw [hinv, ← huP']; exact hu_inv
    have hGt : Gᵀ = G := by ext i k; simp [G, fullCauchy, cauchyMat, add_comm]
    calc G = 1 * G := by rw [Matrix.one_mul]
      _ = (G * Pᵀ * Wdiag * P) * G := by rw [h3]
      _ = (P * G)ᵀ * Wdiag * (P * G) := by
          rw [Matrix.transpose_mul, hGt]; simp only [Matrix.mul_assoc]
  let P0 := jacobiMat l t
  let W0 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
    Matrix.diagonal (fun k : Fin (l + 1) => 2 * (k.val : ℝ) + 2 * t)
  have hGAA_inv_eq : D_A * G_AA * D_A = P0ᵀ * W0 * P0 := by
    have h1 : P0 * G_AA * P0ᵀ * W0 = 1 := by
      have hG0 : G_AA = fullCauchy l t := rfl
      rw [hG0, jacobiMat_mul_fullCauchy_mul_transpose l t ht]
      ext i k
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · have hpos : 2 * (i.val : ℝ) + 2 * t ≠ 0 := by positivity
        field_simp [hpos]
      · rfl
    have h2 : P0 * (G_AA * (P0ᵀ * W0)) = 1 := by simpa only [Matrix.mul_assoc] using h1
    obtain ⟨uP0, huP0⟩ := jacobiMat_isUnit l t ht
    have h3 : (G_AA * (P0ᵀ * W0)) * P0 = 1 := by
      let uP0i : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := ↑(uP0⁻¹)
      have huP0' : (uP0 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) = P0 := huP0
      have hu0_inv : uP0i * (uP0 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) = 1 := by
        exact_mod_cast uP0.inv_mul
      have hinv : G_AA * (P0ᵀ * W0) = uP0i := by
        calc G_AA * (P0ᵀ * W0)
            = uP0i * (P0 * (G_AA * (P0ᵀ * W0))) := by
              rw [← Matrix.mul_assoc uP0i, ← huP0', hu0_inv, Matrix.one_mul]
          _ = uP0i := by rw [h2, Matrix.mul_one]
      rw [hinv, ← huP0']; exact hu0_inv
    have h4 : G_AA * (P0ᵀ * W0 * P0) = 1 := by simpa only [Matrix.mul_assoc] using h3
    calc D_A * G_AA * D_A
        = (D_A * G_AA * D_A) * 1 := by rw [Matrix.mul_one]
      _ = (D_A * G_AA * D_A) * (G_AA * (P0ᵀ * W0 * P0)) := by rw [h4]
      _ = ((D_A * G_AA * D_A) * G_AA) * (P0ᵀ * W0 * P0) := by simp only [Matrix.mul_assoc]
      _ = P0ᵀ * W0 * P0 := by rw [hGA_L, Matrix.one_mul]
  let embedB : (Fin (n - j) → ℝ) → (Fin (n + 1) → ℝ) := fun z r =>
    if h : j + 1 ≤ r.val then z ⟨r.val - (j + 1), by omega⟩ else 0
  have hsum_embedB (f : Fin (n + 1) → ℝ) (z : Fin (n - j) → ℝ) :
      (∑ r : Fin (n + 1), f r * embedB z r) =
        ∑ q : Fin (n - j), f ⟨j + 1 + q.val, by omega⟩ * z q := by
    have hflt : (∑ r : Fin (n + 1), f r * embedB z r) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => j + 1 ≤ r.val), f r * embedB z r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : j + 1 ≤ r.val
      · rw [if_pos hr]
      · rw [if_neg hr]; simp [embedB]; intro h; omega
    rw [hflt]
    refine Finset.sum_bij (fun r hr => (⟨r.val - (j + 1), by have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (n - j)))
      (fun _ _ => Finset.mem_univ _)
      (fun r₁ h₁ r₂ h₂ heq => by
        have hr₁ := (Finset.mem_filter.mp h₁).2; have hr₂ := (Finset.mem_filter.mp h₂).2
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega))
      (fun q _ => ⟨⟨j + 1 + q.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun r hr => by
        have h1 : j + 1 ≤ r.val := (Finset.mem_filter.mp hr).2
        have hidx : (⟨j + 1 + (r.val - (j + 1)), by omega⟩ : Fin (n + 1)) = r :=
          Fin.ext (by dsimp; omega)
        simp only [embedB, dif_pos h1, hidx])
  have hPG_eval (z : Fin (n - j) → ℝ) (k : Fin (n + 1)) :
      ((P * G) *ᵥ embedB z) k =
        Φn k.val * (∑ q : Fin (n - j), C (z q) * Qbasis n t (j + 1 + q.val)).eval
          (-((k.val : ℝ) * ((k.val : ℝ) + 2 * t))) := by
    rw [Matrix.mulVec, dotProduct, hsum_embedB, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Qbasis_eval_eq n t ht k ⟨j + 1 + q.val, by omega⟩]
    have hΦ : (P * G) k ⟨n, Nat.lt_succ_self n⟩ = Φn k.val :=
      jacobiMat_mul_fullCauchy_apply n t ht k ⟨n, Nat.lt_succ_self n⟩
    rw [hΦ, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hP0_eq (z : Fin (n - j) → ℝ) (k : Fin (l + 1)) :
      (P0 *ᵥ (G_AB *ᵥ z)) k = ((P * G) *ᵥ embedB z) ⟨k.val, by omega⟩ := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, hsum_embedB]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    simp only [Matrix.mul_apply, P0, P, jacobiMat, G_AB, G, fullCauchy, cauchyMat, Matrix.of_apply, a, b]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (if i ≤ k.val then cJacobi t k.val i else 0) * (1 / ((i : ℝ) + t + (((j + 1 + q.val : ℕ) : ℝ) + t))))]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (if i ≤ k.val then cJacobi t k.val i else 0) * (1 / ((i : ℝ) + t + (((j + 1 + q.val : ℕ) : ℝ) + t))))]
    exact Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi => by
      have hnk : ¬ i ≤ k.val := by
        have := (Finset.mem_range.not.mp hi); omega
      simp [if_neg hnk])
  have hGBB_ip (z₁ z₂ : Fin (n - j) → ℝ) :
      dotProduct z₁ (G_BB *ᵥ z₂) =
        ∑ k : Fin (n + 1), (2 * (k.val : ℝ) + 2 * t) *
          ((P * G) *ᵥ embedB z₁) k * ((P * G) *ᵥ embedB z₂) k := by
    have h1 : dotProduct z₁ (G_BB *ᵥ z₂) = dotProduct (embedB z₁) (G *ᵥ embedB z₂) := by
      have h2 : dotProduct (embedB z₁) (G *ᵥ embedB z₂) =
          ∑ r : Fin (n + 1), (G *ᵥ embedB z₂) r * embedB z₁ r := by
        simp only [dotProduct]; refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [h2, hsum_embedB]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hsum_embedB, mul_comm]
      congr 1
    conv_lhs =>
      rw [h1, hPG_fact, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [dotProduct, Wdiag, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hGAA_ip (z₁ z₂ : Fin (n - j) → ℝ) :
      dotProduct (G_AB *ᵥ z₁) ((D_A * G_AA * D_A) *ᵥ (G_AB *ᵥ z₂)) =
        ∑ k : Fin (l + 1), (2 * (k.val : ℝ) + 2 * t) *
          ((P * G) *ᵥ embedB z₁) ⟨k.val, by omega⟩ * ((P * G) *ᵥ embedB z₂) ⟨k.val, by omega⟩ := by
    rw [hGAA_inv_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [dotProduct, W0, Matrix.mulVec_diagonal, hP0_eq]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hGAB_z : ∀ k, (D_A * G_AA * D_A) *ᵥ (G_AB *ᵥ zvec k) = (1 - (μ k) ^ 2) • yvec k := by
    intro k
    have h1 : (G_AB * (D_B * G_BB * D_B) * G_BA) *ᵥ yvec k =
        (1 - (μ k) ^ 2) • (G_AA *ᵥ yvec k) := by
      rw [show G_BA = G_ABᵀ from rfl, hschur, Matrix.sub_mulVec, hM2_y k, sub_smul, one_smul]
    calc (D_A * G_AA * D_A) *ᵥ (G_AB *ᵥ zvec k)
        = (D_A * G_AA * D_A) *ᵥ ((G_AB * (D_B * G_BB * D_B) * G_BA) *ᵥ yvec k) := by
          simp only [zvec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (D_A * G_AA * D_A) *ᵥ ((1 - (μ k) ^ 2) • (G_AA *ᵥ yvec k)) := by rw [h1]
      _ = (1 - (μ k) ^ 2) • yvec k := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGA_L, Matrix.one_mulVec]
  refine ⟨μ, fun i k hik => hH_herm.eigenvalues₀_antitone (by exact hik), ?_, hμ_bounds, hunit_card,
    N, L, J, x, w, R, by omega, hx_mono, hw_pos, ?_, ?_⟩
  · rw [← hH_char, hH_herm.charpoly_eq]
    refine Finset.prod_bij (fun k _ => eqv.symm k) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eqv.symm.injective h)
      (fun k _ => ⟨eqv k, Finset.mem_univ _, eqv.symm_apply_apply k⟩) ?_
    intro k _
    rw [← hμ_eq (eqv.symm k), Equiv.apply_symm_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  · intro k hk
    refine ⟨?_, ?_⟩
    · dsimp [R]
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      have hJpos : 0 < J := by
        by_contra hJ0
        have hjn_eq : n = j := by dsimp [J] at hJ0; omega
        have h1 : G_BA *ᵥ yvec k = 0 := by ext r; exact Fin.elim0 (r.cast (by omega))
        exact hk.ne ((hunit_iff k).mpr h1)
      refine ⟨hJpos, fun q _ => ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      rw [Qbasis_natDegree n t ht _ (by omega)]; dsimp [J]; omega
    · intro Q hQ
      obtain ⟨c, rfl⟩ := Qbasis_span n j hjn t ht Q hQ
      have hzeq : dotProduct (G_AB *ᵥ zvec k) ((D_A * G_AA * D_A) *ᵥ (G_AB *ᵥ c)) =
          (1 - (μ k) ^ 2) * dotProduct (zvec k) (G_BB *ᵥ c) := by
        have hsym1 : dotProduct (G_AB *ᵥ zvec k) ((D_A * G_AA * D_A) *ᵥ (G_AB *ᵥ c)) =
            dotProduct ((D_A * G_AA * D_A) *ᵥ (G_AB *ᵥ zvec k)) (G_AB *ᵥ c) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hDAt' : D_Aᵀ = D_A := Matrix.diagonal_transpose _
          have hsym : (D_A * G_AA * D_A)ᵀ = D_A * G_AA * D_A := by
            simp only [Matrix.transpose_mul, hDAt', hGAAt, Matrix.mul_assoc]
          rw [hsym, dotProduct_comm]
        rw [hsym1, hGAB_z k, smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        congr 1
        have hGBA_z : G_BB *ᵥ zvec k = G_BA *ᵥ yvec k := by
          dsimp only [zvec]
          rw [Matrix.mulVec_mulVec, hGB_R, Matrix.one_mulVec]
        rw [show G_ABᵀ = G_BA from rfl, dotProduct_comm, ← hGBA_z, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        have hGBt : G_BBᵀ = G_BB := by ext r s; simp [G_BB, cauchyMat, add_comm]
        rw [hGBt, dotProduct_comm]
      rw [hGAA_ip, hGBB_ip] at hzeq
      have hdiff : (∑ m : Fin (n + 1),
          ((if l < m.val then (1 : ℝ) else 0) - (μ k) ^ 2) *
            (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
              ((P * G) *ᵥ embedB c) m) = 0 := by
        have hsplit_sum : (∑ m : Fin (n + 1),
            (if m.val ≤ l then (1 : ℝ) else 0) *
              (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
                ((P * G) *ᵥ embedB c) m) =
            ∑ m : Fin (l + 1), (2 * (m.val : ℝ) + 2 * t) *
              ((P * G) *ᵥ embedB (zvec k)) ⟨m.val, by omega⟩ *
                ((P * G) *ᵥ embedB c) ⟨m.val, by omega⟩ := by
          have hflt : (∑ m : Fin (n + 1),
              (if m.val ≤ l then (1 : ℝ) else 0) *
                (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
                  ((P * G) *ᵥ embedB c) m) =
              ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => m.val ≤ l),
                (if m.val ≤ l then (1 : ℝ) else 0) *
                  (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
                    ((P * G) *ᵥ embedB c) m := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : m.val ≤ l <;> simp [hm]
          rw [hflt]
          refine Finset.sum_bij
            (fun m hm => (⟨m.val, by have := (Finset.mem_filter.mp hm).2; omega⟩ : Fin (l + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun m₁ _ m₂ _ h => Fin.ext (congrArg (Fin.val : Fin (l + 1) → ℕ) h))
            (fun m _ => ⟨⟨m.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
            (fun m hm => by
              have hle : m.val ≤ l := (Finset.mem_filter.mp hm).2
              have hfin : (⟨m.val, m.isLt⟩ : Fin (n + 1)) = m := rfl
              simp only [if_pos hle, one_mul, hfin])
        rw [← hsplit_sum, Finset.mul_sum] at hzeq
        have hsub : (∑ m : Fin (n + 1),
            ((1 - (μ k) ^ 2) * ((2 * (m.val : ℝ) + 2 * t) *
              ((P * G) *ᵥ embedB (zvec k)) m * ((P * G) *ᵥ embedB c) m) -
            (if m.val ≤ l then (1 : ℝ) else 0) *
              (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
                ((P * G) *ᵥ embedB c) m)) = 0 := by
          rw [Finset.sum_sub_distrib, sub_eq_zero, hzeq]
        calc (∑ m : Fin (n + 1),
              ((if l < m.val then (1 : ℝ) else 0) - (μ k) ^ 2) *
                (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
                  ((P * G) *ᵥ embedB c) m)
            = ∑ m : Fin (n + 1),
                ((1 - (μ k) ^ 2) * ((2 * (m.val : ℝ) + 2 * t) *
                  ((P * G) *ᵥ embedB (zvec k)) m * ((P * G) *ᵥ embedB c) m) -
                (if m.val ≤ l then (1 : ℝ) else 0) *
                  (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
                    ((P * G) *ᵥ embedB c) m) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hml : m.val ≤ l
              · simp only [if_pos hml, if_neg (show ¬ l < m.val by omega)]; ring
              · simp only [if_neg hml, if_pos (show l < m.val by omega)]; ring
          _ = 0 := hsub

      have hreindex : (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - (μ k) ^ 2) *
            w a * (R k).eval (x a) *
              (∑ q : Fin (n - j), C (c q) * Qbasis n t (j + 1 + q.val)).eval (x a)) =
          ∑ m : Fin (n + 1),
            ((if l < m.val then (1 : ℝ) else 0) - (μ k) ^ 2) *
              (2 * (m.val : ℝ) + 2 * t) * ((P * G) *ᵥ embedB (zvec k)) m *
                ((P * G) *ᵥ embedB c) m := by
        refine Finset.sum_bij (fun idx hidx => (⟨n - idx, by have := Finset.mem_range.mp hidx; omega⟩ : Fin (n + 1)))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro idx₁ h₁ idx₂ h₂ heq
          have h1 := Finset.mem_range.mp h₁
          have h2 := Finset.mem_range.mp h₂
          have hv := congrArg Fin.val heq; dsimp at hv; omega
        · intro m _
          exact ⟨n - m.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
        · intro idx hidx
          have hle : idx ≤ n := by have := Finset.mem_range.mp hidx; omega
          have hcond : (idx < L) ↔ (l < n - idx) := by dsimp [L]; omega
          rw [hPG_eval (zvec k), hPG_eval c]
          dsimp only [x, w, R]
          simp only [if_pos hle, hcond]
          ring
      rw [hreindex, hdiff]
  · intro i k hik hi hk A B heq
    have hpoly_zero : C A * R i - C B * R k = 0 := by
      have hJpos : 0 < J := by
        by_contra hJ0
        have hjn_eq : n = j := by dsimp [J] at hJ0; omega
        have h1 : G_BA *ᵥ yvec i = 0 := by ext r; exact Fin.elim0 (r.cast (by omega))
        exact hi.ne ((hunit_iff i).mpr h1)
      have hdeg : (C A * R i - C B * R k).natDegree < N := by
        have hRi : (R i).natDegree < J := by
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨hJpos, fun q _ => (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_⟩
          rw [Qbasis_natDegree n t ht _ (by omega)]; dsimp [J]; omega
        have hRk : (R k).natDegree < J := by
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨hJpos, fun q _ => (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_⟩
          rw [Qbasis_natDegree n t ht _ (by omega)]; dsimp [J]; omega
        have hle : (C A * R i - C B * R k).natDegree < J :=
          (Polynomial.natDegree_sub_le _ _).trans_lt
            (max_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt hRi)
              ((Polynomial.natDegree_C_mul_le _ _).trans_lt hRk))
        dsimp [N, J] at hle ⊢; omega
      apply poly_eq_zero_of_eval_zero (a := fun idx : Fin N => x idx.val)
        (fun a₁ a₂ h => Fin.ext (hx_mono.injective h)) hdeg
      intro idx
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero]
      exact heq idx.val idx.isLt
    have hcomb : (∑ q : Fin (n - j), C (A * zvec i q - B * zvec k q) * Qbasis n t (j + 1 + q.val)) = 0 := by
      rw [← hpoly_zero]
      simp only [R, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sub, map_mul, sub_mul, mul_assoc]
    have hz_eq : A • zvec i = B • zvec k := by
      have h0 := Qbasis_linearIndep n j hjn t ht _ hcomb
      ext q
      have hq := congrFun h0 q
      simp only [Pi.zero_apply] at hq
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    have hy_eq : (A * (1 - (μ i) ^ 2)) • yvec i = (B * (1 - (μ k) ^ 2)) • yvec k := by
      have h1 := congrArg (fun v => (D_A * G_AA * D_A) *ᵥ (G_AB *ᵥ v)) hz_eq
      simp only [Matrix.mulVec_smul, hGAB_z, smul_smul] at h1
      exact h1
    have hcoeff0 : ∀ m : Fin (l + 1),
        (if m = i then A * (1 - (μ i) ^ 2) else if m = k then -(B * (1 - (μ k) ^ 2)) else 0) = 0 := by
      refine Fintype.linearIndependent_iff.mp hy_linIndep _ ?_
      have hsum : (∑ m : Fin (l + 1),
          (if m = i then A * (1 - (μ i) ^ 2) else if m = k then -(B * (1 - (μ k) ^ 2)) else 0) • yvec m) =
          (A * (1 - (μ i) ^ 2)) • yvec i + (-(B * (1 - (μ k) ^ 2))) • yvec k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single k]
        · simp [if_neg hik.symm]
        · intro m hm hmk
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp [if_neg hmi, if_neg hmk]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)).elim
      rw [hsum, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
      exact hy_eq
    have hi_pos : 1 - (μ i) ^ 2 ≠ 0 := by nlinarith [sq_abs (μ i), abs_nonneg (μ i)]
    have hk_pos : 1 - (μ k) ^ 2 ≠ 0 := by nlinarith [sq_abs (μ k), abs_nonneg (μ k)]
    have hA0 := hcoeff0 i
    simp only [↓reduceIte] at hA0
    have hB0 := hcoeff0 k
    simp only [if_neg hik.symm, ↓reduceIte, neg_eq_zero] at hB0
    exact ⟨(mul_eq_zero.mp hA0).resolve_right hi_pos, (mul_eq_zero.mp hB0).resolve_right hk_pos⟩

private lemma list_perm_exists_equiv {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.val] = l₂[(σ i).val] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let e : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      { toFun := Fin.cases 0 (fun j => (σ j).succ)
        invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
        left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    refine ⟨e, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [e]
    · intro j; simpa [e] using hσ j
  | @swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
    · simp
    · simp
    · intro k
      have h0 : (k.succ.succ : Fin (l.length + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h1 : (k.succ.succ : Fin (l.length + 2)) ≠ 1 := by
        intro heq; have := congrArg Fin.val heq; simp at this
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩

private lemma sorted_eq_of_prod_eq {m : ℕ} {a b : Fin m → ℝ} (ha : Antitone a) (hb : Antitone b)
    (hprod : (∏ i : Fin m, (X - C (a i))) = ∏ i : Fin m, (X - C (b i))) : a = b := by
  have hroots : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
    have h1 := congrArg Polynomial.roots hprod
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _),
        Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)] at h1
    simpa [Polynomial.roots_X_sub_C] using h1
  have hperm : List.Perm (List.ofFn a) (List.ofFn b) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map]
    exact hroots
  have hsort_a : (List.ofFn a).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact ha (Fin.mk_le_mk.mpr hij.le)
  have hsort_b : (List.ofFn b).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hb (Fin.mk_le_mk.mpr hij.le)
  have heq : List.ofFn a = List.ofFn b := hperm.eq_of_pairwise' hsort_a hsort_b
  exact List.ofFn_injective heq

private lemma equiv_of_prod_eq {m : ℕ} {a b : Fin m → ℝ}
    (hprod : (∏ i : Fin m, (X - C (a i))) = ∏ i : Fin m, (X - C (b i))) :
    ∃ σ : Fin m ≃ Fin m, ∀ i, a (σ i) = b i := by
  have hroots : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
    have h1 := congrArg Polynomial.roots hprod
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _),
        Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)] at h1
    simpa [Polynomial.roots_X_sub_C] using h1
  have hperm : List.Perm (List.ofFn a) (List.ofFn b) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map]
    exact hroots
  obtain ⟨σ, hσ⟩ := list_perm_exists_equiv hperm
  let e1 : Fin (List.ofFn a).length ≃ Fin m := finCongr List.length_ofFn
  let e2 : Fin (List.ofFn b).length ≃ Fin m := finCongr List.length_ofFn
  refine ⟨e2.symm.trans (σ.symm.trans e1), fun i => ?_⟩
  have h := hσ (σ.symm (e2.symm i))
  simp only [Equiv.apply_symm_apply, List.getElem_ofFn] at h
  convert h using 2 <;> (ext; simp [e1, e2])

private lemma continuousOn_charpoly_eval {m : ℕ} (M : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, ContinuousOn (fun t => M t i j) (Set.Icc 0 1)) (x : ℝ) :
    ContinuousOn (fun t => (M t).charpoly.eval x) (Set.Icc 0 1) := by
  have heq : (fun t => (M t).charpoly.eval x) =
      fun t => (Matrix.diagonal (fun _ : Fin m => x) - M t).det := by
    ext t
    change (Polynomial.evalRingHom x) ((M t).charmatrix.det) = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
      Polynomial.eval_C]
    split_ifs <;> simp
  rw [heq]
  simp only [Matrix.det_apply]
  refine continuousOn_finsetSum _ fun σ _ => ContinuousOn.const_smul ?_ _
  refine continuousOn_finsetProd _ fun i _ => ?_
  exact continuousOn_const.sub (hM (σ i) i)

private lemma sorted_roots_continuousOn {m : ℕ} (M : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, ContinuousOn (fun t => M t i j) (Set.Icc 0 1))
    (μ : ℝ → Fin m → ℝ)
    (hanti : ∀ t ∈ Set.Icc (0 : ℝ) 1, Antitone (μ t))
    (hbdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, |μ t k| ≤ 1)
    (hchar : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).charpoly = ∏ k : Fin m, (X - C (μ t k))) :
    ∀ k : Fin m, ContinuousOn (fun t => μ t k) (Set.Icc 0 1) := by
  intro k
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  by_contra hnc
  push Not at hnc
  have hex : ∀ r : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1, dist t t₀ < 1 / ((r : ℝ) + 1) ∧ ε ≤ dist (μ t k) (μ t₀ k) :=
    fun r => hnc (1 / ((r : ℝ) + 1)) (by positivity)
  choose seq hseq_mem hseq_dist hseq_far using hex
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun r hr => (hseq_dist r).trans ?_⟩
    have hr' : 1 / δ < (r : ℝ) + 1 := by
      have : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ).mp hr'
    linarith
  let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmemK : ∀ r, μ (seq r) ∈ K := fun r j _ => abs_le.mp (hbdd (seq r) (hseq_mem r) j)
  obtain ⟨ν, hνK, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hmemK
  have hν_coord : ∀ j, Filter.Tendsto (fun r => μ (seq (φ r)) j) Filter.atTop (nhds (ν j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp hφ_tend
  have hν_anti : Antitone ν := by
    intro i j hij
    exact le_of_tendsto_of_tendsto (hν_coord j) (hν_coord i)
      (Filter.Eventually.of_forall fun r => hanti (seq (φ r)) (hseq_mem (φ r)) hij)
  have hprod_eq : (∏ j : Fin m, (X - C (ν j))) = ∏ j : Fin m, (X - C (μ t₀ j)) := by
    apply poly_eq_of_eval_eq (a := fun i : Fin (m + 1) => (i.val : ℝ))
      (fun i₁ i₂ h => Fin.ext (Nat.cast_injective h))
    · have hd : (∏ j : Fin m, (X - C (ν j))).natDegree = m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
        simp
      omega
    · have hd : (∏ j : Fin m, (X - C (μ t₀ j))).natDegree = m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
        simp
      omega
    · intro x
      have hsub_tend : Filter.Tendsto (seq ∘ φ) Filter.atTop (nhdsWithin t₀ (Set.Icc 0 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hseq_tend.comp hφ_mono.tendsto_atTop)
          (Filter.Eventually.of_forall fun r => hseq_mem (φ r))
      have hlim_rhs : Filter.Tendsto (fun r => (M (seq (φ r))).charpoly.eval (x.val : ℝ))
          Filter.atTop (nhds ((M t₀).charpoly.eval (x.val : ℝ))) :=
        (continuousOn_charpoly_eval M hM (x.val : ℝ) t₀ ht₀).tendsto.comp hsub_tend
      have hlim_lhs : Filter.Tendsto (fun r => (M (seq (φ r))).charpoly.eval (x.val : ℝ))
          Filter.atTop (nhds ((∏ j : Fin m, (X - C (ν j))).eval (x.val : ℝ))) := by
        have heq_r : ∀ r, (M (seq (φ r))).charpoly.eval (x.val : ℝ) =
            ∏ j : Fin m, ((x.val : ℝ) - μ (seq (φ r)) j) := fun r => by
          rw [hchar (seq (φ r)) (hseq_mem (φ r)), Polynomial.eval_prod]
          simp
        simp_rw [heq_r, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact tendsto_finsetProd _ fun j _ => tendsto_const_nhds.sub (hν_coord j)
      rw [← hchar t₀ ht₀]
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hν_eq : ν = μ t₀ := sorted_eq_of_prod_eq hν_anti (hanti t₀ ht₀) hprod_eq
  have hdist_lim : Filter.Tendsto (fun r => dist (μ (seq (φ r)) k) (μ t₀ k)) Filter.atTop (nhds 0) := by
    rw [← dist_self (μ t₀ k), ← hν_eq]
    exact (hν_coord k).dist tendsto_const_nhds
  have hge : ε ≤ 0 := ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun r => hseq_far (φ r))
  linarith

private theorem proof_H4R1H4R1_H3 : H4R1H4R1_H3 := by
  unfold H4R1H4R1_H3
  intro M n j l u hlj hjn hu
  have hM_eq_orig : M = Morig := rfl
  rw [hM_eq_orig] at hu ⊢

  have hpos_spec (t : ℝ) (ht : 0 < t) := Mfamily_pos_spectral n j l hlj hjn t ht

  have hzero_data :
      (∀ i < l, u i ≠ 0 ∧ |u i| ≤ 1) ∧
      (Finset.univ.filter fun i : Fin l => |u i.val| = 1).card = l - min l (n - j) ∧
      ∃ (N L J : ℕ) (x w : ℕ → ℝ) (R : Fin l → ℝ[X]),
        L ≤ N ∧ StrictMono x ∧ (∀ a < N, 0 < w a) ∧
        (∀ i : Fin l, |u i.val| < 1 → (R i).natDegree < J ∧
          ∀ Q : ℝ[X], Q.natDegree < J →
            (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - (u i.val)^2) *
              w a * (R i).eval (x a) * Q.eval (x a)) = 0) ∧
        ∀ i k : Fin l, i ≠ k → |u i.val| < 1 → |u k.val| < 1 →
          ∀ A B : ℝ, (∀ a < N, A * (R i).eval (x a) = B * (R k).eval (x a)) →
            A = 0 ∧ B = 0 := by
    cases l with
    | zero =>
      refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, by simp,
        0, 0, 0, Nat.cast, fun _ => 1, fun i => Fin.elim0 i, le_rfl,
        Nat.strictMono_cast, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ l' =>
      have hj1 : 1 ≤ j := by omega
      have hn1 : 1 ≤ n := by omega
      obtain ⟨μp, _, hchar_p, hbdd_p, hcard_p, N, L, J, x, w, Rp, hLN, hx, hw, hRp, hindep_p⟩ :=
        Mfamily_pos_spectral (n - 1) (j - 1) l' (by omega) (by omega) 1 (by norm_num)
      have hM1 : Mfamily (n - 1) (j - 1) l' 1 = Morig n j (l' + 1) := by
        rw [Mfamily_at_one, show n - 1 + 1 = n by omega, show j - 1 + 1 = j by omega]
      rw [hM1, hu] at hchar_p
      have hchar_fin : (∏ i : Fin (l' + 1), (X - C (u i.val))) =
          ∏ k : Fin (l' + 1), (X - C (μp k)) := by
        rwa [Fin.prod_univ_eq_prod_range (fun i => X - C (u i))]
      obtain ⟨τ, hτ⟩ := equiv_of_prod_eq hchar_fin.symm
      refine ⟨?_, ?_, N, L, J, x, w, fun i => Rp (τ i), hLN, hx, hw, ?_, ?_⟩
      · intro i hi
        rw [← hτ ⟨i, hi⟩]
        exact hbdd_p (τ ⟨i, hi⟩)
      · have hcard_eq : (Finset.univ.filter fun i : Fin (l' + 1) => |u i.val| = 1).card =
            (Finset.univ.filter fun k : Fin (l' + 1) => |μp k| = 1).card := by
          refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨Finset.mem_univ _, by rw [hτ i]; exact hi.2⟩
          · intro i₁ _ i₂ _ h; exact τ.injective h
          · intro k hk
            rw [Finset.mem_filter] at hk
            exact ⟨τ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← hτ (τ.symm k), Equiv.apply_symm_apply]; exact hk.2⟩, Equiv.apply_symm_apply τ k⟩
        rw [hcard_eq, hcard_p, show n - 1 - (j - 1) = n - j by omega]
      · intro i hi
        rw [← hτ i] at hi ⊢
        exact hRp (τ i) hi
      · intro i k hik hi hk
        rw [← hτ i] at hi
        rw [← hτ k] at hk
        exact hindep_p (τ i) (τ k) (fun h => hik (τ.injective h)) hi hk
  obtain ⟨hu_bdd, hu_card, N0, L0, J0, x0, w0, R0, hLN0, hx0, hw0, hR0, hindep0⟩ := hzero_data

  let u0 : Fin (l + 1) → ℝ := Fin.cases 1 (fun i => -u i.val)
  let s0List : List ℝ := (Multiset.ofList (List.ofFn u0)).sort (· ≥ ·)
  have hs0_len : s0List.length = l + 1 := by simp [s0List]
  let μ0 : Fin (l + 1) → ℝ := fun k => s0List.get (k.cast hs0_len.symm)
  have hμ0_anti : Antitone μ0 := by
    intro i k hik
    have hp : s0List.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    rcases hik.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hp i.val k.val (by omega) (by omega) hlt
  have hμ0_char : (Mfamily n j l 0).charpoly = ∏ k : Fin (l + 1), (X - C (μ0 k)) := by
    rw [Mfamily_at_zero_charpoly n j l u hu]
    have h1 : (X - C (1 : ℝ)) * ∏ i ∈ range l, (X - C (-u i)) =
        ∏ i : Fin (l + 1), (X - C (u0 i)) := by
      rw [Fin.prod_univ_succ, ← Fin.prod_univ_eq_prod_range (fun i => X - C (-u i))]
      rfl
    rw [h1]
    have hperm : List.Perm (List.ofFn u0) (List.ofFn μ0) := by
      rw [← Multiset.coe_eq_coe]
      have hs : (s0List : Multiset ℝ) = Multiset.ofList (List.ofFn u0) := Multiset.sort_eq _ _
      have hof : List.ofFn μ0 = s0List :=
        List.ext_getElem (by simp [hs0_len]) (fun i h1 h2 => by
          simp only [List.getElem_ofFn, μ0, List.get_eq_getElem, Fin.val_cast])
      rw [hof, hs]
    have hprod_perm : ((List.ofFn u0).map (fun r => X - C r)).prod =
        ((List.ofFn μ0).map (fun r => X - C r)).prod := (hperm.map _).prod_eq
    have hfin_prod (f : Fin (l + 1) → ℝ) :
        ((List.ofFn f).map (fun r => X - C r)).prod = ∏ i : Fin (l + 1), (X - C (f i)) := by
      rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
    rwa [hfin_prod u0, hfin_prod μ0] at hprod_perm
  let μ : ℝ → Fin (l + 1) → ℝ := fun t =>
    if ht : 0 < t then (hpos_spec t ht).choose else μ0
  have hμ_anti : ∀ t ∈ Set.Icc (0 : ℝ) 1, Antitone (μ t) := by
    intro t ht
    by_cases hpos : 0 < t
    · simp only [μ, dif_pos hpos]; exact (hpos_spec t hpos).choose_spec.1
    · simp only [μ, dif_neg hpos]; exact hμ0_anti
  have hμ_char : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Mfamily n j l t).charpoly =
      ∏ k : Fin (l + 1), (X - C (μ t k)) := by
    intro t ht
    by_cases hpos : 0 < t
    · simp only [μ, dif_pos hpos]; exact (hpos_spec t hpos).choose_spec.2.1
    · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht.1
      subst ht0; simp only [μ, dif_neg hpos]; exact hμ0_char

  have hprod0 : (∏ k : Fin (l + 1), (X - C (μ 0 k))) = ∏ i : Fin (l + 1), (X - C (u0 i)) := by
    rw [← hμ_char 0 (by simp), Mfamily_at_zero_charpoly n j l u hu, Fin.prod_univ_succ,
      ← Fin.prod_univ_eq_prod_range (fun i => X - C (-u i))]
    rfl
  obtain ⟨σ, hσ⟩ := equiv_of_prod_eq hprod0
  have hμ_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, μ t k ≠ 0 ∧ |μ t k| ≤ 1 := by
    intro t ht k
    by_cases hpos : 0 < t
    · simp only [μ, dif_pos hpos]; exact (hpos_spec t hpos).choose_spec.2.2.1 k
    · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht.1
      subst ht0
      have hkeq : μ 0 k = u0 (σ.symm k) := by rw [← hσ (σ.symm k), Equiv.apply_symm_apply]
      rw [hkeq]
      refine Fin.cases ?_ ?_ (σ.symm k)
      · simp [u0]
      · intro i
        simp only [u0, Fin.cases_succ, neg_ne_zero, abs_neg]
        exact hu_bdd i.val i.isLt
  have hμ_cont : ∀ k : Fin (l + 1), ContinuousOn (fun t => μ t k) (Set.Icc 0 1) :=
    sorted_roots_continuousOn (Mfamily n j l) (Mfamily_continuousOn n j l) μ hμ_anti
      (fun t ht k => (hμ_bdd t ht k).2) hμ_char

  let pCount : ℝ → ℕ := fun t => (Finset.univ.filter fun k : Fin (l + 1) => μ t k = 1).card
  let mCount : ℝ → ℕ := fun t => (Finset.univ.filter fun k : Fin (l + 1) => μ t k = -1).card
  have hpm_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      pCount t + mCount t = (Finset.univ.filter fun k : Fin (l + 1) => |μ t k| = 1).card := by
    intro t _
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k; simp [Finset.mem_filter, abs_eq (zero_le_one' ℝ)]
    · rw [Finset.disjoint_filter]; intro k _ h1 h2; linarith
  have hpm_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, pCount t + mCount t = (l + 1) - min (l + 1) (n - j) := by
    intro t ht
    rw [hpm_sum t ⟨ht.1.le, ht.2⟩]
    simp only [μ, dif_pos ht.1]
    exact (hpos_spec t ht.1).choose_spec.2.2.2.1
  have hpm_zero : pCount 0 + mCount 0 = 1 + (l - min l (n - j)) := by
    rw [hpm_sum 0 (by simp)]
    have hcard_u0 : (Finset.univ.filter fun k : Fin (l + 1) => |μ 0 k| = 1).card =
        (Finset.univ.filter fun i : Fin (l + 1) => |u0 i| = 1).card := by
      refine Finset.card_bij (fun k _ => σ.symm k) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ _, by rw [← hσ (σ.symm k), Equiv.apply_symm_apply]; exact hk.2⟩
      · intro k₁ _ k₂ _ h; exact σ.symm.injective h
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hσ i]; exact hi.2⟩,
          Equiv.symm_apply_apply σ i⟩
    rw [hcard_u0]
    have hsplit : (Finset.univ.filter fun i : Fin (l + 1) => |u0 i| = 1) =
        insert 0 ((Finset.univ.filter fun i : Fin l => |u i.val| = 1).map
          ⟨Fin.succ, Fin.succ_injective l⟩) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [u0]
      · intro i'; simp [u0, Fin.succ_ne_zero]
    rw [hsplit, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_map, hu_card]
    ring

  have hp_iff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin (l + 1)) :
      μ t k = 1 ↔ k.val < pCount t := by
    have hsub : (Finset.univ.filter fun i : Fin (l + 1) => μ t i = 1) =
        Finset.univ.filter fun i : Fin (l + 1) => i.val < pCount t := by

      have hinit : ∀ i₁ i₂ : Fin (l + 1), i₁ ≤ i₂ → μ t i₂ = 1 → μ t i₁ = 1 := fun i₁ i₂ hle h2 =>
        le_antisymm ((abs_le.mp (hμ_bdd t ht i₁).2).2) (h2 ▸ hμ_anti t ht hle)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have hsub1 : (Finset.univ.filter fun r : Fin (l + 1) => r.val ≤ i.val) ⊆
            Finset.univ.filter fun r : Fin (l + 1) => μ t r = 1 := fun r hr =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit r i (Finset.mem_filter.mp hr).2 hi⟩
        have hle1 := Finset.card_le_card hsub1
        have hcard_le : (Finset.univ.filter fun r : Fin (l + 1) => r.val ≤ i.val).card = i.val + 1 := by
          refine Eq.trans ?_ (Finset.card_range (i.val + 1))
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
          · intro r₁ _ r₂ _ h; exact Fin.ext h
          · intro v hv
            have hlt : v < i.val + 1 := Finset.mem_range.mp hv
            exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
        dsimp [pCount]; omega
      · intro hi
        by_contra hne
        have hsub2 : (Finset.univ.filter fun r : Fin (l + 1) => μ t r = 1) ⊆
            Finset.univ.filter fun r : Fin (l + 1) => r.val < i.val := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          exact hne (hinit i r (by omega) hr.2)
        have hle2 := Finset.card_le_card hsub2
        have hcard_lt : (Finset.univ.filter fun r : Fin (l + 1) => r.val < i.val).card = i.val := by
          refine Eq.trans ?_ (Finset.card_range i.val)
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro r₁ _ r₂ _ h; exact Fin.ext h
          · intro v hv
            have hlt : v < i.val := Finset.mem_range.mp hv
            exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        dsimp [pCount] at hi; omega
    have := Finset.ext_iff.mp hsub k
    simpa [Finset.mem_filter] using this
  have hm_iff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin (l + 1)) :
      μ t k = -1 ↔ l + 1 - mCount t ≤ k.val := by
    have hinit : ∀ i₁ i₂ : Fin (l + 1), i₁ ≤ i₂ → μ t i₁ = -1 → μ t i₂ = -1 := fun i₁ i₂ hle h1 =>
      le_antisymm (h1 ▸ hμ_anti t ht hle) ((abs_le.mp (hμ_bdd t ht i₂).2).1)
    constructor
    · intro hk
      have hsub1 : (Finset.univ.filter fun r : Fin (l + 1) => k.val ≤ r.val) ⊆
          Finset.univ.filter fun r : Fin (l + 1) => μ t r = -1 := fun r hr =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit k r (Finset.mem_filter.mp hr).2 hk⟩
      have hle1 := Finset.card_le_card hsub1
      have hcard_ge : (Finset.univ.filter fun r : Fin (l + 1) => k.val ≤ r.val).card = l + 1 - k.val := by
        have : (Finset.univ.filter fun r : Fin (l + 1) => k.val ≤ r.val) =
            (Finset.Ico k.val (l + 1)).attach.map
              ⟨fun r => ⟨r.val, (Finset.mem_Ico.mp r.2).2⟩,
                fun r₁ r₂ h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and]
          constructor
          · intro hr; exact ⟨⟨r.val, Finset.mem_Ico.mpr ⟨hr, r.isLt⟩⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact (Finset.mem_Ico.mp hv).1
        rw [this, Finset.card_map, Finset.card_attach, Nat.card_Ico]
      dsimp [mCount]; omega
    · intro hk
      by_contra hne
      have hsub2 : (Finset.univ.filter fun r : Fin (l + 1) => μ t r = -1) ⊆
          Finset.univ.filter fun r : Fin (l + 1) => k.val < r.val := by
        intro r hr
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        exact hne (hinit r k (by omega) hr.2)
      have hle2 := Finset.card_le_card hsub2
      have hcard_gt : (Finset.univ.filter fun r : Fin (l + 1) => k.val < r.val).card = l - k.val := by
        have : (Finset.univ.filter fun r : Fin (l + 1) => k.val < r.val) =
            (Finset.Ico (k.val + 1) (l + 1)).attach.map
              ⟨fun r => ⟨r.val, (Finset.mem_Ico.mp r.2).2⟩,
                fun r₁ r₂ h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, true_and]
          constructor
          · intro hr; exact ⟨⟨r.val, Finset.mem_Ico.mpr ⟨hr, r.isLt⟩⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact (Finset.mem_Ico.mp hv).1
        rw [this, Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega
      dsimp [mCount] at hk; omega

  have hpm_const : ∀ t ∈ Set.Ioc (0 : ℝ) 1, pCount t = pCount 1 ∧ mCount t = mCount 1 := by
    let r := (l + 1) - min (l + 1) (n - j)
    have h1mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hr1 : pCount 1 + mCount 1 = r := hpm_pos 1 h1mem
    have hp_ge : ∀ t ∈ Set.Ioc (0 : ℝ) 1, pCount 1 ≤ pCount t := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hp1_pos : 0 < pCount 1 := by omega
      have hrt : pCount t + mCount t = r := hpm_pos t ht
      have hmt_gt : mCount 1 < mCount t := by omega
      have hr_le : r ≤ l + 1 := by dsimp [r]; omega
      let kp : Fin (l + 1) := ⟨pCount 1 - 1, by omega⟩
      let km : Fin (l + 1) := ⟨l + 1 - (mCount 1 + 1), by omega⟩
      let ψ : ℝ → ℝ := fun s => -(μ s kp + μ s km)
      have hψ_cont : ContinuousOn ψ (Set.Icc t 1) :=
        ((hμ_cont kp).add (hμ_cont km)).neg.mono (fun s hs => ⟨ht.1.le.trans hs.1, hs.2⟩)
      have hψ_ne : ∀ s ∈ Set.Icc t 1, ψ s ≠ 0 := by
        intro s hs
        have hsIoc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
        have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hsIoc.1.le, hsIoc.2⟩
        have hrs : pCount s + mCount s = r := hpm_pos s hsIoc
        by_cases hps : pCount 1 ≤ pCount s
        · have hkp1 : μ s kp = 1 := (hp_iff s hsIcc kp).mpr (by dsimp [kp]; omega)
          have hkm_ne : μ s km ≠ -1 := fun h => by
            have := (hm_iff s hsIcc km).mp h; dsimp [km] at this; omega
          have hkm_gt : -1 < μ s km := lt_of_le_of_ne (abs_le.mp (hμ_bdd s hsIcc km).2).1 hkm_ne.symm
          dsimp [ψ]; linarith
        · have hkm1 : μ s km = -1 := (hm_iff s hsIcc km).mpr (by dsimp [km]; omega)
          have hkp_ne : μ s kp ≠ 1 := fun h => by
            have := (hp_iff s hsIcc kp).mp h; dsimp [kp] at this; omega
          have hkp_lt : μ s kp < 1 := lt_of_le_of_ne (abs_le.mp (hμ_bdd s hsIcc kp).2).2 hkp_ne
          dsimp [ψ]; linarith
      have hψ1_neg : ψ 1 < 0 := by
        have hkp1 : μ 1 kp = 1 := (hp_iff 1 (by simp) kp).mpr (by dsimp [kp]; omega)
        have hkm_ne : μ 1 km ≠ -1 := fun h => by
          have := (hm_iff 1 (by simp) km).mp h; dsimp [km] at this; omega
        have hkm_gt : -1 < μ 1 km := lt_of_le_of_ne (abs_le.mp (hμ_bdd 1 (by simp) km).2).1 hkm_ne.symm
        dsimp [ψ]; linarith
      have hψt_pos : 0 < ψ t := by
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have hkm1 : μ t km = -1 := (hm_iff t htIcc km).mpr (by dsimp [km]; omega)
        have hkp_ne : μ t kp ≠ 1 := fun h => by
          have := (hp_iff t htIcc kp).mp h; dsimp [kp] at this; omega
        have hkp_lt : μ t kp < 1 := lt_of_le_of_ne (abs_le.mp (hμ_bdd t htIcc kp).2).2 hkp_ne
        dsimp [ψ]; linarith
      obtain ⟨s, hs, hψ0⟩ := intermediate_value_Icc' ht.2 hψ_cont
        (show (0 : ℝ) ∈ Set.Icc (ψ 1) (ψ t) from ⟨hψ1_neg.le, hψt_pos.le⟩)
      exact hψ_ne s hs hψ0
    have hm_ge : ∀ t ∈ Set.Ioc (0 : ℝ) 1, mCount 1 ≤ mCount t := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hm1_pos : 0 < mCount 1 := by omega
      have hrt : pCount t + mCount t = r := hpm_pos t ht
      have hpt_gt : pCount 1 < pCount t := by omega
      have hr_le : r ≤ l + 1 := by dsimp [r]; omega
      let kp : Fin (l + 1) := ⟨pCount 1, by omega⟩
      let km : Fin (l + 1) := ⟨l + 1 - mCount 1, by omega⟩
      let ψ : ℝ → ℝ := fun s => μ s kp + μ s km
      have hψ_cont : ContinuousOn ψ (Set.Icc t 1) :=
        ((hμ_cont kp).add (hμ_cont km)).mono (fun s hs => ⟨ht.1.le.trans hs.1, hs.2⟩)
      have hψ_ne : ∀ s ∈ Set.Icc t 1, ψ s ≠ 0 := by
        intro s hs
        have hsIoc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
        have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hsIoc.1.le, hsIoc.2⟩
        have hrs : pCount s + mCount s = r := hpm_pos s hsIoc
        by_cases hms : mCount 1 ≤ mCount s
        · have hkm1 : μ s km = -1 := (hm_iff s hsIcc km).mpr (by dsimp [km]; omega)
          have hkp_ne : μ s kp ≠ 1 := fun h => by
            have := (hp_iff s hsIcc kp).mp h; dsimp [kp] at this; omega
          have hkp_lt : μ s kp < 1 := lt_of_le_of_ne (abs_le.mp (hμ_bdd s hsIcc kp).2).2 hkp_ne
          dsimp [ψ]; linarith
        · have hkp1 : μ s kp = 1 := (hp_iff s hsIcc kp).mpr (by dsimp [kp]; omega)
          have hkm_ne : μ s km ≠ -1 := fun h => by
            have := (hm_iff s hsIcc km).mp h; dsimp [km] at this; omega
          have hkm_gt : -1 < μ s km := lt_of_le_of_ne (abs_le.mp (hμ_bdd s hsIcc km).2).1 hkm_ne.symm
          dsimp [ψ]; linarith
      have hψ1_neg : ψ 1 < 0 := by
        have hkm1 : μ 1 km = -1 := (hm_iff 1 (by simp) km).mpr (by dsimp [km]; omega)
        have hkp_ne : μ 1 kp ≠ 1 := fun h => by
          have := (hp_iff 1 (by simp) kp).mp h; dsimp [kp] at this; omega
        have hkp_lt : μ 1 kp < 1 := lt_of_le_of_ne (abs_le.mp (hμ_bdd 1 (by simp) kp).2).2 hkp_ne
        dsimp [ψ]; linarith
      have hψt_pos : 0 < ψ t := by
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have hkp1 : μ t kp = 1 := (hp_iff t htIcc kp).mpr (by dsimp [kp]; omega)
        have hkm_ne : μ t km ≠ -1 := fun h => by
          have := (hm_iff t htIcc km).mp h; dsimp [km] at this; omega
        have hkm_gt : -1 < μ t km := lt_of_le_of_ne (abs_le.mp (hμ_bdd t htIcc km).2).1 hkm_ne.symm
        dsimp [ψ]; linarith
      obtain ⟨s, hs, hψ0⟩ := intermediate_value_Icc' ht.2 hψ_cont
        (show (0 : ℝ) ∈ Set.Icc (ψ 1) (ψ t) from ⟨hψ1_neg.le, hψt_pos.le⟩)
      exact hψ_ne s hs hψ0
    intro t ht
    have h1 := hp_ge t ht
    have h2 := hm_ge t ht
    have hrt := hpm_pos t ht
    exact ⟨by omega, by omega⟩

  let v : ℝ → ℕ → ℝ := fun t i => if hi : i < l + 1 then μ t (σ ⟨i, hi⟩) else 0
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [v, Nat.zero_lt_succ, ↓reduceDIte]
    exact hσ 0
  · intro i hi
    simp only [v, show i + 1 < l + 1 by omega, ↓reduceDIte]
    exact hσ ⟨i + 1, by omega⟩
  · rw [← Mfamily_at_one, hμ_char 1 (by simp)]
    rw [← Fin.prod_univ_eq_prod_range (fun i => X - C (v 1 i))]
    refine Finset.prod_bij (fun k _ => σ.symm k) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => σ.symm.injective h)
      (fun i _ => ⟨σ i, Finset.mem_univ _, Equiv.symm_apply_apply σ i⟩) ?_
    intro k _
    have hfin : (⟨(σ.symm k).val, (σ.symm k).isLt⟩ : Fin (l + 1)) = σ.symm k := rfl
    simp only [v, (σ.symm k).isLt, ↓reduceDIte, hfin, Equiv.apply_symm_apply]
  · intro i hi
    simp only [v, dif_pos hi]
    exact hμ_cont (σ ⟨i, hi⟩)
  · intro t ht i hi
    simp only [v, dif_pos hi]
    exact hμ_bdd t ht (σ ⟨i, hi⟩)
  · -- Unit boundary persistence!
    intro t ht i k hik hk
    have hi : i < l + 1 := hik.trans hk
    simp only [v, dif_pos hi, dif_pos hk]
    let r := (l + 1) - min (l + 1) (n - j)
    by_cases hr2 : 2 ≤ r
    · -- When r ≥ 2, l > n - j, so pCount 0 + mCount 0 = r = pCount 1 + mCount 1!
      have hr0 : pCount 0 + mCount 0 = r := by
        rw [hpm_zero]; dsimp [r] at hr2 ⊢; omega

      have hp0_ge : pCount 1 ≤ pCount 0 := by
        by_contra hlt
        have hpos1 : 0 < pCount 1 := by omega
        have hidx : pCount 1 - 1 < l + 1 := by
          have : pCount 1 ≤ l + 1 := (Finset.card_filter_le _ _).trans (by simp)
          omega
        let kp : Fin (l + 1) := ⟨pCount 1 - 1, hidx⟩
        have hconst1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, μ s kp = 1 := fun s hs =>
          (hp_iff s ⟨hs.1.le, hs.2⟩ kp).mpr (by rw [(hpm_const s hs).1]; dsimp [kp]; omega)
        have hlim : Filter.Tendsto (fun s => μ s kp) (nhdsWithin 0 (Set.Ioc 0 1)) (nhds (μ 0 kp)) :=
          (hμ_cont kp 0 (by simp)).mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
        have hlim1 : Filter.Tendsto (fun s => μ s kp) (nhdsWithin 0 (Set.Ioc 0 1)) (nhds 1) :=
          tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioc 0 1, self_mem_nhdsWithin, fun s hs => (hconst1 s hs).symm⟩)
        have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
        have h0eq : μ 0 kp = 1 := tendsto_nhds_unique hlim hlim1
        have := (hp_iff 0 (by simp) kp).mp h0eq
        dsimp [kp] at this; omega
      have hm0_ge : mCount 1 ≤ mCount 0 := by
        by_contra hlt
        have hpos1 : 0 < mCount 1 := by omega
        have hle1 : mCount 1 ≤ l + 1 := (Finset.card_filter_le _ _).trans (by simp)
        let km : Fin (l + 1) := ⟨l + 1 - mCount 1, by omega⟩
        have hconst1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, μ s km = -1 := fun s hs =>
          (hm_iff s ⟨hs.1.le, hs.2⟩ km).mpr (by rw [(hpm_const s hs).2])
        have hlim : Filter.Tendsto (fun s => μ s km) (nhdsWithin 0 (Set.Ioc 0 1)) (nhds (μ 0 km)) :=
          (hμ_cont km 0 (by simp)).mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
        have hlim1 : Filter.Tendsto (fun s => μ s km) (nhdsWithin 0 (Set.Ioc 0 1)) (nhds (-1)) :=
          tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Set.Ioc 0 1, self_mem_nhdsWithin, fun s hs => (hconst1 s hs).symm⟩)
        have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
        have h0eq : μ 0 km = -1 := tendsto_nhds_unique hlim hlim1
        have := (hm_iff 0 (by simp) km).mp h0eq
        dsimp [km] at this; omega
      have h1mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have hr1 : pCount 1 + mCount 1 = r := hpm_pos 1 h1mem
      have hp0_eq : pCount 0 = pCount 1 := by omega
      have hm0_eq : mCount 0 = mCount 1 := by omega
      have hsame : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin (l + 1),
          |μ s m| = 1 ↔ m.val < pCount 1 ∨ l + 1 - mCount 1 ≤ m.val := by
        intro s hs m
        have hpm_s : pCount s = pCount 1 ∧ mCount s = mCount 1 := by
          rcases hs.1.eq_or_lt with rfl | hpos
          · exact ⟨hp0_eq, hm0_eq⟩
          · exact hpm_const s ⟨hpos, hs.2⟩
        rw [abs_eq (zero_le_one' ℝ), hp_iff s hs m, hm_iff s hs m, hpm_s.1, hpm_s.2]
      rw [hsame t ht, hsame t ht, hsame 0 (by simp), hsame 0 (by simp)]
    · -- When r ≤ 1, at most ONE index has |μ s m| = 1 for every s ∈ [0, 1]!
      have hcard_le1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (Finset.univ.filter fun m : Fin (l + 1) => |μ s m| = 1).card ≤ 1 := by
        intro s hs
        rw [← hpm_sum s hs]
        rcases hs.1.eq_or_lt with rfl | hpos
        · rw [hpm_zero]; dsimp [r] at hr2; omega
        · rw [hpm_pos s ⟨hpos, hs.2⟩]; dsimp [r] at hr2; omega
      have hno_pair (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
          ¬(|μ s (σ ⟨i, hi⟩)| = 1 ∧ |μ s (σ ⟨k, hk⟩)| = 1) := by
        rintro ⟨h1, h2⟩
        have hne : σ ⟨i, hi⟩ ≠ σ ⟨k, hk⟩ := fun h => hik.ne (congrArg Fin.val (σ.injective h))
        have hsub : ({σ ⟨i, hi⟩, σ ⟨k, hk⟩} : Finset (Fin (l + 1))) ⊆
            Finset.univ.filter fun m : Fin (l + 1) => |μ s m| = 1 := by
          intro m hm
          rw [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
        have h2le : 2 ≤ (Finset.univ.filter fun m : Fin (l + 1) => |μ s m| = 1).card := by
          calc 2 = ({σ ⟨i, hi⟩, σ ⟨k, hk⟩} : Finset (Fin (l + 1))).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hsub
        have := hcard_le1 s hs
        omega
      exact ⟨fun h => (hno_pair t ht h).elim, fun h => (hno_pair 0 (by simp) h).elim⟩
  · -- Discrete concentration eigenpolynomials for every t ∈ [0, 1]
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hpos
    · -- t = 0: reuse R0 from Morig n j l!
      refine ⟨N0, L0, J0, x0, w0, fun i => if h : 1 ≤ i ∧ i < l + 1 then R0 ⟨i - 1, by omega⟩ else 0,
        hLN0, hx0, hw0, ?_, ?_⟩
      · intro i hi hlt
        simp only [v, dif_pos hi] at hlt ⊢
        have hi1 : 1 ≤ i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          have hz : (⟨0, hi⟩ : Fin (l + 1)) = 0 := rfl
          rw [hz, hσ 0] at hlt
          simp [u0] at hlt
        have hcond : 1 ≤ i ∧ i < l + 1 := ⟨hi1, hi⟩
        simp only [dif_pos hcond]
        have heq : μ 0 (σ ⟨i, hi⟩) = -u (i - 1) := by
          rw [hσ ⟨i, hi⟩]
          have : (⟨i, hi⟩ : Fin (l + 1)) = Fin.succ ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; rfl
        rw [heq] at hlt ⊢
        rw [abs_neg] at hlt
        simpa [neg_sq] using hR0 ⟨i - 1, by omega⟩ hlt
      · intro i k hik hk hi_lt hk_lt A B heq
        have hi : i < l + 1 := hik.trans hk
        simp only [v, dif_pos hi, dif_pos hk] at hi_lt hk_lt
        have hi1 : 1 ≤ i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          have hz : (⟨0, hi⟩ : Fin (l + 1)) = 0 := rfl
          rw [hz, hσ 0] at hi_lt
          simp [u0] at hi_lt
        have hk1 : 1 ≤ k := by omega
        have heqi : μ 0 (σ ⟨i, hi⟩) = -u (i - 1) := by
          rw [hσ ⟨i, hi⟩]
          have : (⟨i, hi⟩ : Fin (l + 1)) = Fin.succ ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; rfl
        have heqk : μ 0 (σ ⟨k, hk⟩) = -u (k - 1) := by
          rw [hσ ⟨k, hk⟩]
          have : (⟨k, hk⟩ : Fin (l + 1)) = Fin.succ ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; rfl
        rw [heqi, abs_neg] at hi_lt
        rw [heqk, abs_neg] at hk_lt
        have hci : 1 ≤ i ∧ i < l + 1 := ⟨hi1, hi⟩
        have hck : 1 ≤ k ∧ k < l + 1 := ⟨hk1, hk⟩
        have heq' : ∀ a < N0, A * (R0 ⟨i - 1, by omega⟩).eval (x0 a) =
            B * (R0 ⟨k - 1, by omega⟩).eval (x0 a) := by
          intro a ha
          simpa only [dif_pos hci, dif_pos hck] using heq a ha
        exact hindep0 ⟨i - 1, by omega⟩ ⟨k - 1, by omega⟩ (fun h => by
          have := congrArg Fin.val h; dsimp at this; omega) hi_lt hk_lt A B heq'
    · -- t > 0: directly from hμ_pos_choice t hpos!
      obtain ⟨N, L, J, x, w, Rt, hLN, hx, hw, hRt, hindep_t⟩ :=
        (hpos_spec t hpos).choose_spec.2.2.2.2
      refine ⟨N, L, J, x, w, fun i => if hi : i < l + 1 then Rt (σ ⟨i, hi⟩) else 0,
        hLN, hx, hw, ?_, ?_⟩
      · intro i hi hlt
        simp only [v, dif_pos hi, μ, dif_pos hpos] at hlt ⊢
        exact hRt (σ ⟨i, hi⟩) hlt
      · intro i k hik hk hi_lt hk_lt A B heq
        have hi : i < l + 1 := hik.trans hk
        simp only [v, dif_pos hi, dif_pos hk, μ, dif_pos hpos] at hi_lt hk_lt
        simp only [dif_pos hi, dif_pos hk] at heq
        exact hindep_t (σ ⟨i, hi⟩) (σ ⟨k, hk⟩)
          (fun h => hik.ne (congrArg Fin.val (σ.injective h))) hi_lt hk_lt A B heq

open scoped Kronecker

private noncomputable def diagTorus (θ : ℝ) : SU2 :=
  ⟨Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply,
          ← Complex.exp_conj, ← Complex.exp_add]
    · simp [Matrix.det_diagonal, ← Complex.exp_add]⟩

private noncomputable def rotMat (α : ℝ) : SU2 :=
  ⟨!![(Real.cos α : ℂ), -(Real.sin α : ℂ); (Real.sin α : ℂ), (Real.cos α : ℂ)], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]
      · exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq α :
          Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1)
      · ring
      · ring
      · exact_mod_cast (by rw [add_comm]; simpa [sq] using Real.cos_sq_add_sin_sq α :
          Real.sin α * Real.sin α + Real.cos α * Real.cos α = 1)
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_cast
      have := Real.cos_sq_add_sin_sq α
      nlinarith⟩

private noncomputable def weylJ : SU2 :=
  ⟨!![(0 : ℂ), -1; 1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · simp [Matrix.det_fin_two]⟩

private lemma su2_entries (g : SU2) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := g
    M 1 1 = star (M 0 0) ∧ M 0 1 = -star (M 1 0) ∧
      ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 1 := by
  intro M
  have hmem := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  have hu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hmem.1
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hmem.2
  have h00 : star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have h01 : star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have h11 : M 1 1 = star (M 0 0) := by
    linear_combination -M 1 1 * h00 + M 1 0 * h01 + star (M 0 0) * hdet
  have h01' : M 0 1 = -star (M 1 0) := by
    linear_combination -M 0 1 * h00 + M 0 0 * h01 - star (M 1 0) * hdet
  have hnorm : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.one_re, RCLike.star_def] at hre
    have hc (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rwa [hc, hc] at hre
  exact ⟨h11, h01', hnorm⟩

private lemma weylJ_conj (g : SU2) :
    (weylJ : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ).map star =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (weylJ : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h11, h01, _⟩ := su2_entries g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylJ, Matrix.mul_apply, Fin.sum_univ_two, h11, h01]

private lemma su2_conj_diag (g : SU2) :
    ∃ h : SU2, h⁻¹ * g * h = diagTorus (Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  have hsu := su2_entries g
  have h11 : M 1 1 = star (M 0 0) := hsu.1
  have h01 : M 0 1 = -star (M 1 0) := hsu.2.1
  have hnorm : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 1 := hsu.2.2
  let c : ℝ := (M 0 0).re
  have hc_abs : -1 ≤ c ∧ c ≤ 1 := by
    have h1 : c ^ 2 ≤ ‖M 0 0‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (M 0 0).im]
    have h2 : ‖M 0 0‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖M 1 0‖]
    have h3 : c ^ 2 ≤ 1 := h1.trans h2
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using h3))
  let θ : ℝ := Real.arccos c
  have hcos : Real.cos θ = c := Real.cos_arccos hc_abs.1 hc_abs.2
  have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; rw [hcos] at this; linarith
  let lam : ℂ := Complex.exp (θ * Complex.I)
  have hlam_exp : lam = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [lam]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hlam_re : lam.re = c := by
    rw [hlam_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, hcos]
    ring
  have hlam_im : lam.im = Real.sin θ := by
    rw [hlam_exp]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hlam_inv : lam⁻¹ = star lam := by
    simp [lam, ← Complex.exp_neg, ← Complex.exp_conj]
  have htr : M 0 0 + M 1 1 = lam + star lam := by
    apply Complex.ext
    · simp only [Complex.add_re, h11, Complex.star_def, Complex.conj_re, hlam_re, c]
    · simp only [Complex.add_im, h11, Complex.star_def, Complex.conj_im, add_neg_cancel]
  have hlam_eq : lam * star lam = 1 := by
    rw [← hlam_inv]; exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hfrom_eig : ∀ u : Fin 2 → ℂ, ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 →
      M *ᵥ u = lam • u →
      ∃ h : SU2, h⁻¹ * g * h = diagTorus θ := by
    intro u hunorm hu_eig
    let Hmat : Matrix (Fin 2) (Fin 2) ℂ := !![u 0, -star (u 1); u 1, star (u 0)]
    have hHmem : Hmat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      have hc0 : star (u 0) * u 0 + star (u 1) * u 1 = 1 := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.one_re, RCLike.star_def]
          have hc (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          rwa [hc, hc]
        · simp only [Complex.add_im, Complex.one_im, RCLike.star_def]
          have hc (z : ℂ) : (starRingEnd ℂ z * z).im = 0 := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
          simp [hc]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Hmat, Matrix.mul_apply, Fin.sum_univ_two]
        · exact hc0
        · ring
        · ring
        · rw [mul_comm (u 1), mul_comm (u 0), add_comm]; exact hc0
      · simp only [Hmat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hc0
    let h : SU2 := ⟨Hmat, hHmem⟩
    refine ⟨h, ?_⟩
    apply Subtype.ext
    have hprod : ((h⁻¹ * g * h : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = lam ∧
        ((h⁻¹ * g * h : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have hcol : ∀ i, (M * Hmat) i 0 = lam * Hmat i 0 := fun i => by
        fin_cases i <;>
          simpa [Hmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hu_eig _
      have hhinv : ((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = Hmatᴴ := by
        have h1 : ((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * Hmat = 1 :=
          congrArg (fun x : SU2 => (x : Matrix (Fin 2) (Fin 2) ℂ)) (inv_mul_cancel h)
        have h2 : Hmat * Hmatᴴ = 1 := by
          have := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp h.2).1
          rwa [Matrix.star_eq_conjTranspose] at this
        calc ((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)
            = ((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * (Hmat * Hmatᴴ) := by rw [h2, Matrix.mul_one]
          _ = (((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * Hmat) * Hmatᴴ := by rw [Matrix.mul_assoc]
          _ = Hmatᴴ := by rw [h1, Matrix.one_mul]
      have hmul : ((h⁻¹ * g * h : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = Hmatᴴ * (M * Hmat) := by
        have hcoe (a b : SU2) : ((a * b : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
            (a : Matrix (Fin 2) (Fin 2) ℂ) * (b : Matrix (Fin 2) (Fin 2) ℂ) := rfl
        rw [hcoe, hcoe, hhinv, Matrix.mul_assoc]
      rw [hmul]
      have hu' : Hmatᴴ * Hmat = 1 := by
        have := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp h.2).1
        rwa [Matrix.star_eq_conjTranspose] at this
      constructor
      · have h0 := congrFun (congrFun hu' 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h0
        rw [Matrix.mul_apply, Fin.sum_univ_two, hcol 0, hcol 1]
        linear_combination lam * h0
      · have h1 := congrFun (congrFun hu' 1) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
        rw [Matrix.mul_apply, Fin.sum_univ_two, hcol 0, hcol 1]
        linear_combination lam * h1
    obtain ⟨k11, k01, _⟩ := su2_entries (h⁻¹ * g * h)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagTorus, Matrix.diagonal_apply, hprod.1, hprod.2, k11, k01, lam, ← Complex.exp_conj]
  by_cases hm01 : M 0 1 = 0
  · have hm10 : M 1 0 = 0 := by rw [h01] at hm01; simpa using hm01
    have hnorm0 : ‖M 0 0‖ ^ 2 = 1 := by rw [hm10, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm; exact hnorm
    have him_sq : (M 0 0).im ^ 2 = Real.sin θ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm0
      dsimp [c] at hsin_sq; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · apply hfrom_eig ![1, 0] (by simp)
      ext i; fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
        exact Complex.ext (by simp [hlam_re, c]) (by simp [hlam_im, him])
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm10]
    · apply hfrom_eig ![0, 1] (by simp)
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm01]
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_add, mul_one, Pi.smul_apply, smul_eq_mul]
        rw [h11]
        exact Complex.ext (by simp [hlam_re, c]) (by simp [hlam_im, him])
  · let v : Fin 2 → ℂ := ![M 0 1, lam - M 0 0]
    have hv_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      have h0 : 0 < ‖M 0 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm01)
      dsimp [v]; linarith [sq_nonneg ‖lam - M 0 0‖]
    let r : ℝ := Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    let u : Fin 2 → ℂ := (r⁻¹ : ℂ) • v
    have hunorm : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, ← mul_add, inv_pow]
      rw [Real.sq_sqrt hv_pos.le]
      exact inv_mul_cancel₀ hv_pos.ne'
    have hv_eig : M *ᵥ v = lam • v := by
      ext i; fin_cases i
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp only [Fin.mk_one, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
        have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
        linear_combination -hdet + lam * htr + hlam_eq
    apply hfrom_eig u hunorm
    dsimp only [u]
    rw [Matrix.mulVec_smul, hv_eig, smul_comm]

private noncomputable def cohVec (m : ℕ) (v : Fin 2 → ℂ) : Fin (m + 1) → ℂ :=
  fun i => (Real.sqrt (m.choose i.val) : ℂ) * (v 0) ^ (m - i.val) * (v 1) ^ i.val

private lemma dotProduct_star_cohVec (m : ℕ) (v w : Fin 2 → ℂ) :
    dotProduct (star (cohVec m v)) (cohVec m w) = (dotProduct (star v) w) ^ m := by
  simp only [dotProduct, Pi.star_apply, cohVec, Fin.sum_univ_two]
  rw [add_comm (star (v 0) * w 0), add_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    star ((Real.sqrt (m.choose i) : ℂ) * (v 0) ^ (m - i) * (v 1) ^ i) *
      ((Real.sqrt (m.choose i) : ℂ) * (w 0) ^ (m - i) * (w 1) ^ i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : ((Real.sqrt (m.choose i) : ℂ) * (Real.sqrt (m.choose i) : ℂ)) = (m.choose i : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, mul_pow]
  linear_combination (starRingEnd ℂ (v 0) ^ (m - i) * w 0 ^ (m - i) *
    starRingEnd ℂ (v 1) ^ i * w 1 ^ i) * hsq

private lemma eq_zero_of_forall_cohVec {m : ℕ} {f : (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hf : ∀ v : Fin 2 → ℂ, f (cohVec m v) = 0) : f = 0 := by
  let P : ℂ[X] := ∑ i : Fin (m + 1),
    C ((Real.sqrt (m.choose i.val) : ℂ) * f (Pi.single i 1)) * X ^ i.val
  have hP_eval : ∀ z : ℂ, P.eval z = 0 := by
    intro z
    have hcoh : cohVec m ![1, z] =
        ∑ i : Fin (m + 1), ((Real.sqrt (m.choose i.val) : ℂ) * z ^ i.val) • Pi.single i 1 := by
      ext j
      simp only [cohVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [if_neg hij.symm]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h0 := hf ![1, z]
    rw [hcoh, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    rw [← h0]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree < m + 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.zero_lt_succ m, fun i _ => ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      rw [Polynomial.natDegree_X_pow]; exact i.isLt
    have hsub : (Finset.univ.image (fun i : Fin (m + 1) => (i.val : ℂ))).val ≤ P.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨i, _, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hP_eval _)
    have hcard : m + 1 ≤ P.roots.card := by
      have hinj : Function.Injective (fun i : Fin (m + 1) => (i.val : ℂ)) := fun i₁ i₂ h =>
        Fin.ext (Nat.cast_injective h)
      have h1 : (Finset.univ.image (fun i : Fin (m + 1) => (i.val : ℂ))).card = m + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      calc m + 1 = (Finset.univ.image (fun i : Fin (m + 1) => (i.val : ℂ))).val.card := h1.symm
        _ ≤ P.roots.card := Multiset.card_le_card hsub
    have hle := Polynomial.card_roots' P
    omega
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin (m + 1), v i • Pi.single i 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  have hc : P.coeff i.val = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
  rw [Finset.sum_eq_single i] at hc
  · simp only [↓reduceIte, mul_one] at hc
    have hsq_ne : (Real.sqrt (m.choose i.val) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp i.isLt))).ne'
    have hf0 : f (Pi.single i 1) = 0 := (mul_eq_zero.mp hc).resolve_left hsq_ne
    simp [hf0]
  · intro j _ hji
    simp [if_neg (fun h => hji (Fin.ext h).symm)]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma matrix_eq_of_mulVec_cohVec {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (h : ∀ v : Fin 2 → ℂ, A *ᵥ cohVec m v = B *ᵥ cohVec m v) : A = B := by
  ext i j
  let f : (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ((A - B) *ᵥ x) i
      map_add' := fun x y => by simp [Matrix.mulVec_add]
      map_smul' := fun c x => by simp [Matrix.mulVec_smul] }
  have hf : f = 0 := eq_zero_of_forall_cohVec fun v => by
    simp [f, Matrix.sub_mulVec, h v]
  have h1 := congrArg (fun g => g (Pi.single j 1)) hf
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.sub_apply] at h1
  exact sub_eq_zero.mp h1

private noncomputable def stdMat (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j =>
    (((Real.sqrt (m.choose i.val) / Real.sqrt (m.choose j.val)) : ℝ) : ℂ) *
      ∑ p ∈ range (j.val + 1),
        (((m - i.val).choose p : ℂ) * (i.val.choose (j.val - p) : ℂ) *
          (A 0 0) ^ (m - i.val - p) * (A 0 1) ^ p *
          (A 1 0) ^ (i.val - (j.val - p)) * (A 1 1) ^ (j.val - p))

private lemma stdMat_mulVec_cohVec (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    stdMat m A *ᵥ cohVec m v = cohVec m (A *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, stdMat, Matrix.of_apply, cohVec, Fin.sum_univ_two]
  have hcancel : (∑ j : Fin (m + 1),
      (((Real.sqrt (m.choose i.val) / Real.sqrt (m.choose j.val)) : ℝ) : ℂ) *
        (∑ p ∈ range (j.val + 1),
          (((m - i.val).choose p : ℂ) * (i.val.choose (j.val - p) : ℂ) *
            (A 0 0) ^ (m - i.val - p) * (A 0 1) ^ p *
            (A 1 0) ^ (i.val - (j.val - p)) * (A 1 1) ^ (j.val - p))) *
        ((Real.sqrt (m.choose j.val) : ℂ) * (v 0) ^ (m - j.val) * (v 1) ^ j.val)) =
      (Real.sqrt (m.choose i.val) : ℂ) *
        ∑ j ∈ range (m + 1), ∑ p ∈ range (j + 1),
          ((m - i.val).choose p : ℂ) * (i.val.choose (j - p) : ℂ) *
            (A 0 0) ^ (m - i.val - p) * (A 0 1) ^ p *
            (A 1 0) ^ (i.val - (j - p)) * (A 1 1) ^ (j - p) *
            (v 0) ^ (m - j) * (v 1) ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (((Real.sqrt (m.choose i.val) / Real.sqrt (m.choose j)) : ℝ) : ℂ) *
        (∑ p ∈ range (j + 1),
          (((m - i.val).choose p : ℂ) * (i.val.choose (j - p) : ℂ) *
            (A 0 0) ^ (m - i.val - p) * (A 0 1) ^ p *
            (A 1 0) ^ (i.val - (j - p)) * (A 1 1) ^ (j - p))) *
        ((Real.sqrt (m.choose j) : ℂ) * (v 0) ^ (m - j) * (v 1) ^ j))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsq_ne : (Real.sqrt (m.choose j) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hjle)).ne'
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp [hsq_ne]
  rw [hcancel, mul_assoc (Real.sqrt (m.choose i.val) : ℂ)]
  congr 1

  rw [add_comm (A 0 0 * v 0), add_pow, add_comm (A 1 0 * v 0), add_pow,
    Finset.sum_mul_sum, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx hne
    have hx1 : x.1 ∈ range (m + 1) := (Finset.mem_sigma.mp hx).1
    have hx2 : x.2 ∈ range (x.1 + 1) := (Finset.mem_sigma.mp hx).2
    have hle1 : x.2 ≤ m - i.val := by
      by_contra h
      have h0 : (m - i.val).choose x.2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      exact hne (by simp [h0])
    have hle2 : x.1 - x.2 ≤ i.val := by
      by_contra h
      have h0 : i.val.choose (x.1 - x.2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      exact hne (by simp [h0])
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩
  · intro x hx _ y hy _ heq
    have hx2 : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).2)
    have hy2 : y.2 ≤ y.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hy).2)
    have h1 : x.2 = y.2 := congrArg Sigma.fst heq
    have h2 : x.1 - x.2 = y.1 - y.2 := by simpa [h1] using eq_of_heq (Sigma.ext_iff.mp heq).2
    exact Sigma.ext (by omega) (heq_of_eq h1)
  · intro y hy hne
    have hy1 : y.1 ≤ m - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hy).1)
    have hy2 : y.2 ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hy).2)
    have hmem : (⟨y.1 + y.2, y.1⟩ : (j : ℕ) × ℕ) ∈ (range (m + 1)).sigma (fun j => range (j + 1)) :=
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩
    refine ⟨⟨y.1 + y.2, y.1⟩, hmem, ?_, Sigma.ext rfl (heq_of_eq (by dsimp; omega))⟩
    intro h0
    apply hne
    dsimp only at h0
    have hexp : m - (y.1 + y.2) = (m - i.val - y.1) + (i.val - y.2) := by omega
    have hsub : y.1 + y.2 - y.1 = y.2 := by omega
    rw [hsub, hexp, pow_add, pow_add] at h0
    simp only [mul_pow]
    linear_combination h0
  · intro x hx hne
    have hx2 : x.2 ≤ x.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).2)
    have hle1 : x.2 ≤ m - i.val := by
      by_contra h
      exact hne (by simp [Nat.choose_eq_zero_of_lt (by omega : m - i.val < x.2)])
    have hle2 : x.1 - x.2 ≤ i.val := by
      by_contra h
      exact hne (by simp [Nat.choose_eq_zero_of_lt (by omega : i.val < x.1 - x.2)])
    have hexp1 : m - x.1 = (m - i.val - x.2) + (i.val - (x.1 - x.2)) := by omega
    have hexp2 : x.1 = x.2 + (x.1 - x.2) := by omega
    rw [show v 0 ^ (m - x.1) = v 0 ^ (m - i.val - x.2) * v 0 ^ (i.val - (x.1 - x.2)) by
          rw [← pow_add]; congr 1,
        show v 1 ^ x.1 = v 1 ^ x.2 * v 1 ^ (x.1 - x.2) by
          rw [← pow_add]; congr 1]
    simp only [mul_pow]
    ring

private lemma stdMat_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    stdMat m (A * B) = stdMat m A * stdMat m B := by
  apply matrix_eq_of_mulVec_cohVec
  intro v
  rw [← Matrix.mulVec_mulVec, stdMat_mulVec_cohVec, stdMat_mulVec_cohVec, stdMat_mulVec_cohVec,
    Matrix.mulVec_mulVec]

private lemma stdMat_one (m : ℕ) : stdMat m 1 = 1 := by
  apply matrix_eq_of_mulVec_cohVec
  intro v
  rw [stdMat_mulVec_cohVec, Matrix.one_mulVec, Matrix.one_mulVec]

private lemma stdMat_conjTranspose (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (stdMat m A)ᴴ = stdMat m Aᴴ := by

  have hinner (v w : Fin 2 → ℂ) :
      dotProduct (star (cohVec m v)) ((stdMat m A)ᴴ *ᵥ cohVec m w) =
        dotProduct (star (cohVec m v)) (stdMat m Aᴴ *ᵥ cohVec m w) := by
    have h1 : dotProduct (star (cohVec m v)) ((stdMat m A)ᴴ *ᵥ cohVec m w) =
        dotProduct (star (stdMat m A *ᵥ cohVec m v)) (cohVec m w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, stdMat_mulVec_cohVec, stdMat_mulVec_cohVec, dotProduct_star_cohVec, dotProduct_star_cohVec]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Fin.sum_univ_two, star_add, star_mul']
    ring
  apply matrix_eq_of_mulVec_cohVec
  intro w
  let g : (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => dotProduct x (star (((stdMat m A)ᴴ - stdMat m Aᴴ) *ᵥ cohVec m w))
      map_add' := fun x y => by simp [add_dotProduct]
      map_smul' := fun c x => by simp [smul_dotProduct] }
  have hg : g = 0 := eq_zero_of_forall_cohVec fun v => by
    have h0 : dotProduct (star (cohVec m v)) (((stdMat m A)ᴴ - stdMat m Aᴴ) *ᵥ cohVec m w) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hinner v w, sub_self]
    have hconj := congrArg star h0
    simpa [g, dotProduct, star_sum, star_mul', mul_comm] using hconj
  ext i
  have hi := congrArg (fun f => f (Pi.single i 1)) hg
  simp only [g, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, dotProduct,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.star_apply, Matrix.sub_mulVec, Pi.sub_apply, star_eq_zero] at hi
  exact sub_eq_zero.mp hi

private lemma stdMat_map_conj (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (stdMat m A).map star = stdMat m (A.map star) := by
  ext i j
  simp only [Matrix.map_apply, stdMat, Matrix.of_apply, Complex.star_def, map_mul, map_sum,
    map_pow, Complex.conj_ofReal, map_natCast]

private lemma stdMat_diag (m : ℕ) (z w : ℂ) :
    stdMat m (Matrix.diagonal ![z, w]) =
      Matrix.diagonal (fun k : Fin (m + 1) => z ^ (m - k.val) * w ^ k.val) := by
  apply matrix_eq_of_mulVec_cohVec
  intro v
  rw [stdMat_mulVec_cohVec]
  ext k
  simp only [cohVec, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  ring

private lemma stdMat_continuous (m : ℕ) :
    Continuous (fun g : SU2 => stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
  apply continuous_matrix
  intro i j
  simp only [stdMat, Matrix.of_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hent (a b : Fin 2) : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) :=
    ((continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val))
  exact (((((continuous_const.mul continuous_const).mul ((hent 0 0).pow _)).mul
    ((hent 0 1).pow _)).mul ((hent 1 0).pow _)).mul ((hent 1 1).pow _))

private noncomputable def stdRep (m : ℕ) : SU2 →* Matrix.unitaryGroup (Fin (m + 1)) ℂ where
  toFun g := ⟨stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, stdMat_conjTranspose, ← stdMat_mul]
    have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
    rw [Matrix.star_eq_conjTranspose] at hu
    rw [hu, stdMat_one]⟩
  map_one' := Subtype.ext (stdMat_one m)
  map_mul' g h := Subtype.ext (stdMat_mul m _ _)

private lemma stdRep_highestWeight (m : ℕ) :
    IsUnitVec (Pi.single (0 : Fin (m + 1)) (1 : ℂ)) ∧
      IsHighestWeight (stdRep m) (Pi.single (0 : Fin (m + 1)) (1 : ℂ)) := by
  refine ⟨?_, ?_⟩
  · unfold IsUnitVec
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro g θ hg
    change stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single 0 1 = _
    rw [hg, stdMat_diag]
    ext k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hk
    · subst hk
      simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_cancel,
        ← Complex.exp_nat_mul]
    · simp

private lemma stdRep_isIrreducible (m : ℕ) : IsIrreducibleRep (stdRep m) := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right

    have hex_w : ∃ w ∈ W, w ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot; ext w; simp only [Submodule.mem_bot]
      exact ⟨fun hw => h w hw, fun hw => hw ▸ W.zero_mem⟩
    obtain ⟨w, hwW, hw0⟩ := hex_w
    have hex_coord : ∀ x ∈ W, ∀ k : Fin (m + 1), x k ≠ 0 → Pi.single k (1 : ℂ) ∈ W := by
      intro x hxW k hxk

      let θ : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
      let lam : Fin (m + 1) → ℂ := fun j =>
        Complex.exp ((((m : ℝ) - 2 * (j.val : ℝ)) * θ : ℝ) * Complex.I)
      have hlam_inj : Function.Injective lam := by
        intro j₁ j₂ heq
        have hdiff := Complex.exp_eq_exp_iff_exists_int.mp heq
        obtain ⟨n, hn⟩ := hdiff
        have him := congrArg Complex.im hn
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_one, mul_zero,
          add_zero, zero_add, sub_zero] at him
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hmul : ((j₂.val : ℝ) - (j₁.val : ℝ)) = 2 * (n : ℝ) * ((m : ℝ) + 1) := by
          have h1 : (((m : ℝ) - 2 * (j₁.val : ℝ)) - ((m : ℝ) - 2 * (j₂.val : ℝ))) *
              (Real.pi / (2 * ((m : ℝ) + 1))) = 2 * (n : ℝ) * Real.pi := by
            dsimp [θ] at him; linarith
          field_simp [hpi, hm1] at h1
          linarith
        have hlt1 : |((j₂.val : ℝ) - (j₁.val : ℝ))| < ((m : ℝ) + 1) := by
          rw [abs_lt]
          have h1 : (j₁.val : ℝ) < (m : ℝ) + 1 := by exact_mod_cast j₁.isLt
          have h2 : (j₂.val : ℝ) < (m : ℝ) + 1 := by exact_mod_cast j₂.isLt
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j₁.val, Nat.cast_nonneg (α := ℝ) j₂.val]
        have hn0 : n = 0 := by
          by_contra hn_ne
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn_ne
          have h2 : 2 * ((m : ℝ) + 1) ≤ |2 * (n : ℝ) * ((m : ℝ) + 1)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
            nlinarith
          rw [← hmul] at h2; linarith
        rw [hn0, Int.cast_zero, mul_zero, zero_mul, sub_eq_zero] at hmul
        exact Fin.ext (Nat.cast_injective hmul.symm)

      let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := stdMat m (diagTorus θ)
      have hT_diag : T = Matrix.diagonal lam := by
        dsimp [T, diagTorus]
        rw [stdMat_diag]
        congr 1; ext j
        simp only [lam, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt)]
        ring
      have hdiag_mem : ∀ s : Finset (Fin (m + 1)),
          Matrix.diagonal (fun r => ∏ j ∈ s, (lam r - lam j)) *ᵥ x ∈ W := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa [Matrix.diagonal_one] using hxW
        | insert j s hj ih =>
          have hstep : Matrix.diagonal (fun r => ∏ a ∈ insert j s, (lam r - lam a)) *ᵥ x =
              T *ᵥ (Matrix.diagonal (fun r => ∏ a ∈ s, (lam r - lam a)) *ᵥ x) -
                lam j • (Matrix.diagonal (fun r => ∏ a ∈ s, (lam r - lam a)) *ᵥ x) := by
            rw [hT_diag]
            ext r
            simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Finset.prod_insert hj]
            ring
          rw [hstep]
          exact W.sub_mem (hW (diagTorus θ) _ ih) (W.smul_mem _ ih)
      have hmem := hdiag_mem (univ.erase k)
      have hP_eval : Matrix.diagonal (fun r => ∏ j ∈ univ.erase k, (lam r - lam j)) *ᵥ x =
          ((∏ j ∈ univ.erase k, (lam k - lam j)) * x k) • Pi.single k 1 := by
        ext r
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hrk
        · subst hrk; ring
        · have hrmem : r ∈ univ.erase k := Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ _⟩
          rw [Finset.prod_eq_zero hrmem (sub_self _), zero_mul, mul_zero]
      have hcoeff_ne : (∏ j ∈ univ.erase k, (lam k - lam j)) * x k ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hlam_inj h).symm)) hxk
      rw [hP_eval] at hmem
      have hsm := W.smul_mem ((∏ j ∈ univ.erase k, (lam k - lam j)) * x k)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hsm

    obtain ⟨k0, hk0⟩ : ∃ k0, w k0 ≠ 0 := Function.ne_iff.mp hw0
    have hek0 : Pi.single k0 (1 : ℂ) ∈ W := hex_coord w hwW k0 hk0

    let r4 := rotMat (Real.pi / 4)
    have hr4_ek0_mem : stdMat m (r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single k0 (1 : ℂ) ∈ W :=
      hW r4 _ hek0
    have he0_coh : Pi.single (0 : Fin (m + 1)) (1 : ℂ) = cohVec m ![1, 0] := by
      ext j
      simp only [Pi.single_apply, cohVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
      split_ifs with hj
      · subst hj; simp
      · have hjpos : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [zero_pow hjpos]
    have h0_ne : (stdMat m (r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single k0 (1 : ℂ)) 0 ≠ 0 := by
      have h1 : (stdMat m (r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single k0 (1 : ℂ)) 0 =
          dotProduct (star (Pi.single (0 : Fin (m + 1)) (1 : ℂ)))
            (stdMat m (r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single k0 (1 : ℂ)) := by
        simp [dotProduct, Pi.single_apply]
      rw [h1]
      have hadj : dotProduct (star (Pi.single (0 : Fin (m + 1)) (1 : ℂ)))
            (stdMat m (r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single k0 (1 : ℂ)) =
          dotProduct (star (stdMat m (r4 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ
            Pi.single (0 : Fin (m + 1)) (1 : ℂ))) (Pi.single k0 (1 : ℂ)) := by
        rw [← stdMat_conjTranspose]
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hadj, he0_coh, stdMat_mulVec_cohVec]
      simp only [dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cohVec]
      have hmul0 : ((r4 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ ![1, 0]) 0 = (Real.cos (Real.pi / 4) : ℂ) := by
        simp [r4, rotMat, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.conj_ofReal, map_ofNat]
      have hmul1 : ((r4 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ ![1, 0]) 1 = -(Real.sin (Real.pi / 4) : ℂ) := by
        simp [r4, rotMat, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.conj_ofReal, map_ofNat]
      rw [hmul0, hmul1]
      have hsq : (Real.sqrt (m.choose k0.val) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp k0.isLt))).ne'
      have hcos : (Real.cos (Real.pi / 4) : ℂ) ≠ 0 := by
        rw [Real.cos_pi_div_four]; exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2 / 2).ne'
      have hsin : -(Real.sin (Real.pi / 4) : ℂ) ≠ 0 := by
        rw [Real.sin_pi_div_four]; exact neg_ne_zero.mpr (by exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2 / 2).ne')
      exact star_ne_zero.mpr (mul_ne_zero (mul_ne_zero hsq (pow_ne_zero _ hcos)) (pow_ne_zero _ hsin))
    have he0 : Pi.single (0 : Fin (m + 1)) (1 : ℂ) ∈ W := hex_coord _ hr4_ek0_mem 0 h0_ne

    have hr4_e0_mem : stdMat m (r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single 0 (1 : ℂ) ∈ W :=
      hW r4 _ he0
    have hall : ∀ j : Fin (m + 1), Pi.single j (1 : ℂ) ∈ W := by
      intro j
      apply hex_coord _ hr4_e0_mem j
      rw [he0_coh, stdMat_mulVec_cohVec]
      simp only [cohVec]
      have hmul0 : ((r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) 0 = (Real.cos (Real.pi / 4) : ℂ) := by
        simp [r4, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmul1 : ((r4 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]) 1 = (Real.sin (Real.pi / 4) : ℂ) := by
        simp [r4, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmul0, hmul1]
      have hsq : (Real.sqrt (m.choose j.val) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))).ne'
      have hcos : (Real.cos (Real.pi / 4) : ℂ) ≠ 0 := by
        rw [Real.cos_pi_div_four]; exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2 / 2).ne'
      have hsin : (Real.sin (Real.pi / 4) : ℂ) ≠ 0 := by
        rw [Real.sin_pi_div_four]; exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2 / 2).ne'
      exact mul_ne_zero (mul_ne_zero hsq (pow_ne_zero _ hcos)) (pow_ne_zero _ hsin)
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin (m + 1), x j • Pi.single j (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem W fun j _ => W.smul_mem _ (hall j)

private noncomputable def chi (m : ℕ) (g : SU2) : ℂ :=
  Matrix.trace (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ))

private lemma chi_continuous (m : ℕ) : Continuous (chi m) := by
  unfold chi Matrix.trace Matrix.diag
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp (stdMat_continuous m))

private lemma chi_conj (m : ℕ) (h g : SU2) : chi m (h⁻¹ * g * h) = chi m g := by
  unfold chi
  have hcoe (a b : SU2) : ((a * b : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (a : Matrix (Fin 2) (Fin 2) ℂ) * (b : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hcoe, hcoe, stdMat_mul, stdMat_mul, Matrix.trace_mul_cycle, ← stdMat_mul, ← hcoe,
    mul_inv_cancel]
  change Matrix.trace (stdMat m 1 * stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [stdMat_one, Matrix.one_mul]

private lemma chi_diagTorus (m : ℕ) (θ : ℝ) :
    chi m (diagTorus θ) =
      ∑ k ∈ range (m + 1), Complex.exp ((((m : ℝ) - 2 * (k : ℝ)) : ℂ) * (θ * Complex.I)) := by
  unfold chi diagTorus
  change Matrix.trace (stdMat m (Matrix.diagonal ![Complex.exp (θ * Complex.I),
    Complex.exp (-(θ * Complex.I))])) = _
  rw [stdMat_diag, Matrix.trace_diagonal, Fin.sum_univ_eq_sum_range (fun k =>
    Complex.exp (θ * Complex.I) ^ (m - k) * Complex.exp (-(θ * Complex.I)) ^ k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [Nat.cast_sub hkm]
  push_cast
  ring

private lemma chi_diagTorus_mul_sin (m : ℕ) (θ : ℝ) :
    chi m (diagTorus θ) * (Real.sin θ : ℂ) = (Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ) := by
  rw [chi_diagTorus]
  have hsin (x : ℝ) : (Real.sin x : ℂ) =
      (Complex.exp (x * Complex.I) - Complex.exp (-(x * Complex.I))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, show -(x : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by ring]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [h2I]
    linear_combination -(Complex.exp (↑x * Complex.I) - Complex.exp (-(↑x * Complex.I))) * Complex.I_sq
  rw [hsin θ, hsin (((m + 1 : ℕ) : ℝ) * θ)]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [← mul_div_assoc, div_eq_div_iff h2I h2I]
  congr 1
  rw [Finset.sum_mul]
  have hterm (k : ℕ) :
      Complex.exp ((((m : ℝ) - 2 * (k : ℝ)) : ℂ) * (θ * Complex.I)) *
        (Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I))) =
      Complex.exp ((((m : ℝ) + 1 - 2 * (k : ℝ)) : ℂ) * (θ * Complex.I)) -
        Complex.exp ((((m : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) : ℂ) * (θ * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; push_cast; ring)
  simp_rw [hterm]
  rw [Finset.sum_range_sub']
  push_cast
  congr 1 <;> (congr 1; ring)

private lemma chi_star (m : ℕ) (g : SU2) : star (chi m g) = chi m g := by
  obtain ⟨h, hh⟩ := su2_conj_diag g
  rw [← chi_conj m h g, hh, chi_diagTorus]
  set θ := Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  rw [star_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, map_sub, Complex.conj_ofReal, map_ofNat]
  rw [Nat.add_sub_cancel, Nat.cast_sub hkm]
  push_cast
  ring

private lemma chi_mul_self (n : ℕ) (g : SU2) :
    (chi n g) ^ 2 = ∑ j ∈ range (n + 1), chi (2 * j) g := by
  obtain ⟨h, hh⟩ := su2_conj_diag g
  rw [← chi_conj n h g, hh]
  have hrhs : (∑ j ∈ range (n + 1), chi (2 * j) g) =
      ∑ j ∈ range (n + 1), chi (2 * j) (diagTorus (Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re)) :=
    Finset.sum_congr rfl fun j _ => by rw [← chi_conj (2 * j) h g, hh]
  rw [hrhs]
  set θ := Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  by_cases hsin : Real.sin θ = 0
  · -- sin θ = 0 ⇒ cos θ = ±1 ⇒ exp(θ I) = ±1 ⇒ chi m (diagTorus θ) = (±1)^m * (m + 1)
    have hcos_sq : Real.cos θ ^ 2 = 1 := by have := Real.cos_sq_add_sin_sq θ; rw [hsin] at this; linarith
    have hexp : Complex.exp (θ * Complex.I) = (Real.cos θ : ℂ) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin,
        Complex.ofReal_zero, zero_mul, add_zero]
    have hval (m : ℕ) : chi m (diagTorus θ) = (Real.cos θ : ℂ) ^ m * ((m + 1 : ℕ) : ℂ) := by
      rw [chi_diagTorus]
      have ht (k : ℕ) (hk : k ≤ m) :
          Complex.exp ((((m : ℝ) - 2 * (k : ℝ)) : ℂ) * (θ * Complex.I)) = (Real.cos θ : ℂ) ^ m := by
        have h1 : Complex.exp ((((m : ℝ) - 2 * (k : ℝ)) : ℂ) * (θ * Complex.I)) =
            Complex.exp (θ * Complex.I) ^ (m - k) * Complex.exp (-(θ * Complex.I)) ^ k := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; rw [Nat.cast_sub hk]; push_cast; ring
        rw [h1, hexp]
        have hneg : Complex.exp (-(θ * Complex.I)) = (Real.cos θ : ℂ) := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, hsin]; simp
        rw [hneg, ← pow_add, Nat.sub_add_cancel hk]
      calc (∑ k ∈ range (m + 1), Complex.exp ((((m : ℝ) - 2 * (k : ℝ)) : ℂ) * (θ * Complex.I)))
          = ∑ _ ∈ range (m + 1), (Real.cos θ : ℂ) ^ m :=
            Finset.sum_congr rfl fun k hk => ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = (Real.cos θ : ℂ) ^ m * ((m + 1 : ℕ) : ℂ) := by simp [mul_comm]
    rw [hval n]
    have hcos2 : (Real.cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast hcos_sq
    have hlhs : ((Real.cos θ : ℂ) ^ n * ((n + 1 : ℕ) : ℂ)) ^ 2 = ((n + 1 : ℕ) : ℂ) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, hcos2, one_pow, one_mul]
    rw [hlhs]
    have hrhs' : (∑ j ∈ range (n + 1), chi (2 * j) (diagTorus θ)) =
        ∑ j ∈ range (n + 1), ((2 * j + 1 : ℕ) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hval (2 * j), pow_mul, hcos2, one_pow, one_mul]
    rw [hrhs']
    have hodd : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 2 = ∑ j ∈ range (k + 1), ((2 * j + 1 : ℕ) : ℂ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring
    exact hodd n
  · have hsinC : (Real.sin θ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hsin)
    apply mul_right_cancel₀ hsinC
    rw [← mul_pow, chi_diagTorus_mul_sin, Finset.sum_mul]
    have hterm (j : ℕ) : chi (2 * j) (diagTorus θ) * (Real.sin θ : ℂ) ^ 2 =
        ((Real.cos ((2 * j : ℕ) * θ) - Real.cos ((2 * (j + 1) : ℕ) * θ)) / 2 : ℝ) := by
      rw [sq, ← mul_assoc, chi_diagTorus_mul_sin]
      norm_cast
      have hprod : Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ) * Real.sin θ =
          (Real.cos ((((2 * j + 1 : ℕ) : ℝ) * θ) - θ) -
            Real.cos ((((2 * j + 1 : ℕ) : ℝ) * θ) + θ)) / 2 := by
        linarith [Real.cos_sub (((2 * j + 1 : ℕ) : ℝ) * θ) θ,
          Real.cos_add (((2 * j + 1 : ℕ) : ℝ) * θ) θ]
      have h1 : (((2 * j + 1 : ℕ) : ℝ) * θ) - θ = ((2 * j : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : (((2 * j + 1 : ℕ) : ℝ) * θ) + θ = ((2 * (j + 1) : ℕ) : ℝ) * θ := by push_cast; ring
      rw [h1, h2] at hprod
      exact hprod
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← Finset.sum_div,
      Finset.sum_range_sub' (fun j => Real.cos ((2 * j : ℕ) * θ))]
    norm_cast
    have h1 : Real.sin (((n + 1 : ℕ) : ℝ) * θ) ^ 2 =
        (1 - Real.cos ((2 * (n + 1) : ℕ) * θ)) / 2 := by
      rw [show ((2 * (n + 1) : ℕ) : ℝ) * θ = 2 * (((n + 1 : ℕ) : ℝ) * θ) by push_cast; ring]
      linarith [Real.cos_two_mul (((n + 1 : ℕ) : ℝ) * θ),
        Real.cos_sq_add_sin_sq (((n + 1 : ℕ) : ℝ) * θ)]
    simpa using h1

private lemma chi_sq_arg (n : ℕ) (g : SU2) :
    chi n (g * g) = ∑ l ∈ range (n + 1), (-1 : ℂ) ^ (n + l) * chi (2 * l) g := by
  obtain ⟨h, hh⟩ := su2_conj_diag g
  have hsq : h⁻¹ * (g * g) * h = diagTorus (2 * Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) := by
    have h1 : h⁻¹ * (g * g) * h = (h⁻¹ * g * h) * (h⁻¹ * g * h) := by group
    rw [h1, hh]
    apply Subtype.ext
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;>
      simp [← Complex.exp_add] <;> (congr 1; push_cast; ring)
  rw [← chi_conj n h (g * g), hsq]
  have hrhs : (∑ l ∈ range (n + 1), (-1 : ℂ) ^ (n + l) * chi (2 * l) g) =
      ∑ l ∈ range (n + 1), (-1 : ℂ) ^ (n + l) *
        chi (2 * l) (diagTorus (Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re)) :=
    Finset.sum_congr rfl fun l _ => by rw [← chi_conj (2 * l) h g, hh]
  rw [hrhs]
  set θ := Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  have hdiag : ∀ m : ℕ, chi m (diagTorus (2 * θ)) =
      ∑ l ∈ range (m + 1), (-1 : ℂ) ^ (m + l) * chi (2 * l) (diagTorus θ) := by
    intro m
    induction m with
    | zero => simp [chi_diagTorus]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hflip : (∑ l ∈ range (m + 1), (-1 : ℂ) ^ (m + 1 + l) * chi (2 * l) (diagTorus θ)) =
          -(∑ l ∈ range (m + 1), (-1 : ℂ) ^ (m + l) * chi (2 * l) (diagTorus θ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [show m + 1 + l = (m + l) + 1 by omega, pow_succ]; ring
      rw [hflip, ← ih]
      have hpow : (-1 : ℂ) ^ (m + 1 + (m + 1)) = 1 := by
        rw [show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul]; norm_num
      rw [hpow, one_mul]
      have hsum_eq : chi (2 * (m + 1)) (diagTorus θ) =
          chi (m + 1) (diagTorus (2 * θ)) + chi m (diagTorus (2 * θ)) := by
        rw [chi_diagTorus, chi_diagTorus, chi_diagTorus]
        have h_even_odd (k : ℕ) (f : ℕ → ℂ) :
            (∑ j ∈ range (2 * (k + 1) + 1), f j) =
              (∑ j ∈ range (k + 2), f (2 * j)) + ∑ j ∈ range (k + 1), f (2 * j + 1) := by
          induction k with
          | zero => simp [Finset.sum_range_succ]; ring
          | succ r ihr =>
            rw [show 2 * (r + 1 + 1) + 1 = (2 * (r + 1) + 1) + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ihr,
              Finset.sum_range_succ (fun j => f (2 * j)) (r + 2),
              Finset.sum_range_succ (fun j => f (2 * j + 1)) (r + 1)]
            have e2 : 2 * (r + 1) + 1 + 1 = 2 * (r + 1 + 1) := by omega
            rw [e2]; ring
        rw [h_even_odd m]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; push_cast; ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; push_cast; ring
      rw [hsum_eq]; ring
  exact hdiag n

private noncomputable def dStdMat (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j =>
    (if i = j then (((m - i.val : ℕ) : ℂ) * B 0 0 + (i.val : ℂ) * B 1 1) else 0) +
    (if j.val = i.val + 1 then B 0 1 * (Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) : ℂ) else 0) +
    (if i.val = j.val + 1 then B 1 0 * (Real.sqrt ((i.val : ℝ) * (m - j.val : ℝ)) : ℂ) else 0)

private lemma dStdMat_hasDerivAt_cohVec (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
    (i : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => (stdMat m (1 + (t : ℂ) • B) *ᵥ cohVec m v) i)
      ((dStdMat m B *ᵥ cohVec m v) i) 0 := by
  have hfun : (fun t : ℝ => (stdMat m (1 + (t : ℂ) • B) *ᵥ cohVec m v) i) =
      fun t : ℝ => (Real.sqrt (m.choose i.val) : ℂ) *
        (v 0 + (t : ℂ) * (B 0 0 * v 0 + B 0 1 * v 1)) ^ (m - i.val) *
        (v 1 + (t : ℂ) * (B 1 0 * v 0 + B 1 1 * v 1)) ^ i.val := by
    ext t
    rw [stdMat_mulVec_cohVec]
    simp only [cohVec, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  rw [hfun]
  have hd0 : HasDerivAt (fun t : ℝ => v 0 + (t : ℂ) * (B 0 0 * v 0 + B 0 1 * v 1))
      (B 0 0 * v 0 + B 0 1 * v 1) 0 := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (B 0 0 * v 0 + B 0 1 * v 1)
    have h2 := (hasDerivAt_const (0 : ℝ) (v 0)).add h1
    simpa [Pi.add_def, one_mul, zero_add] using h2
  have hd1 : HasDerivAt (fun t : ℝ => v 1 + (t : ℂ) * (B 1 0 * v 0 + B 1 1 * v 1))
      (B 1 0 * v 0 + B 1 1 * v 1) 0 := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (B 1 0 * v 0 + B 1 1 * v 1)
    have h2 := (hasDerivAt_const (0 : ℝ) (v 1)).add h1
    simpa [Pi.add_def, one_mul, zero_add] using h2
  have hdp := ((hd0.fun_pow (m - i.val)).fun_mul (hd1.fun_pow i.val)).const_mul (Real.sqrt (m.choose i.val) : ℂ)
  have hdp' : HasDerivAt
      (fun t : ℝ => (Real.sqrt (m.choose i.val) : ℂ) *
        (v 0 + (t : ℂ) * (B 0 0 * v 0 + B 0 1 * v 1)) ^ (m - i.val) *
        (v 1 + (t : ℂ) * (B 1 0 * v 0 + B 1 1 * v 1)) ^ i.val)
      ((Real.sqrt (m.choose i.val) : ℂ) *
        ((((m - i.val : ℕ) : ℂ) * v 0 ^ (m - i.val - 1) * (B 0 0 * v 0 + B 0 1 * v 1)) * v 1 ^ i.val +
          v 0 ^ (m - i.val) * ((i.val : ℂ) * v 1 ^ (i.val - 1) * (B 1 0 * v 0 + B 1 1 * v 1)))) 0 := by
    refine (hdp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)).congr_deriv ?_
    simp
  convert hdp' using 1
  · rw [Matrix.mulVec, dotProduct]

    have hsum_split : (∑ j : Fin (m + 1), dStdMat m B i j * cohVec m v j) =
        (((m - i.val : ℕ) : ℂ) * B 0 0 + (i.val : ℂ) * B 1 1) * cohVec m v i +
        (if h : i.val + 1 < m + 1 then
          B 0 1 * (Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) : ℂ) * cohVec m v ⟨i.val + 1, h⟩
        else 0) +
        (if h : 1 ≤ i.val then
          B 1 0 * (Real.sqrt ((i.val : ℝ) * (m - ((i.val - 1 : ℕ) : ℝ))) : ℂ) * cohVec m v ⟨i.val - 1, by omega⟩
        else 0) := by
      simp only [dStdMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji; simp [if_neg hji.symm]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · split_ifs with hi1
          · rw [Finset.sum_eq_single ⟨i.val + 1, hi1⟩]
            · simp
            · intro j _ hne; simp [if_neg (fun h => hne (Fin.ext h))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · refine Finset.sum_eq_zero fun j _ => ?_
            have hne : j.val ≠ i.val + 1 := by omega
            simp [if_neg hne]
      · split_ifs with hi0
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · simp [show i.val - 1 + 1 = i.val by omega]
          · intro j _ hne
            have hne' : i.val ≠ j.val + 1 := fun h => hne (Fin.ext (by dsimp; omega))
            simp [if_neg hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hne : i.val ≠ j.val + 1 := by omega
          simp [if_neg hne]
    rw [hsum_split]
    have hterm1 : (if h : i.val + 1 < m + 1 then
        B 0 1 * (Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) : ℂ) * cohVec m v ⟨i.val + 1, h⟩
        else 0) =
        (Real.sqrt (m.choose i.val) : ℂ) * ((m - i.val : ℕ) : ℂ) * v 0 ^ (m - i.val - 1) *
          (B 0 1 * v 1) * v 1 ^ i.val := by
      split_ifs with hi1
      · simp only [cohVec]
        have hch : ((m - i.val : ℝ) * (i.val + 1 : ℝ)) * (m.choose (i.val + 1) : ℝ) =
            ((m - i.val : ℝ) ^ 2) * (m.choose i.val : ℝ) := by
          have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m i.val)
          push_cast at h
          have hsub : ((m - i.val : ℕ) : ℝ) = (m : ℝ) - (i.val : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hsub] at h
          linear_combination ((m : ℝ) - (i.val : ℝ)) * h
        have hsq : Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) * Real.sqrt (m.choose (i.val + 1)) =
            (m - i.val : ℝ) * Real.sqrt (m.choose i.val) := by
          rw [← Real.sqrt_mul (by
            have : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i.val ≤ m)
            have : (0 : ℝ) ≤ (m : ℝ) - (i.val : ℝ) := by linarith
            positivity), hch, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by
            have : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i.val ≤ m)
            linarith)]
        have hsqC : (Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) : ℂ) *
            (Real.sqrt (m.choose (i.val + 1)) : ℂ) =
            ((m - i.val : ℕ) : ℂ) * (Real.sqrt (m.choose i.val) : ℂ) := by
          have hsub : ((m - i.val : ℕ) : ℝ) = (m : ℝ) - (i.val : ℝ) := by rw [Nat.cast_sub (by omega)]
          rw [← Complex.ofReal_mul, hsq, ← hsub, Complex.ofReal_mul, Complex.ofReal_natCast]
        rw [show m - (i.val + 1) = m - i.val - 1 by omega, pow_succ]
        linear_combination (B 0 1 * v 0 ^ (m - i.val - 1) * v 1 ^ i.val * v 1) * hsqC
      · have hmi : m - i.val = 0 := by omega
        simp [hmi]
    have hterm2 : (if h : 1 ≤ i.val then
        B 1 0 * (Real.sqrt ((i.val : ℝ) * (m - ((i.val - 1 : ℕ) : ℝ))) : ℂ) * cohVec m v ⟨i.val - 1, by omega⟩
        else 0) =
        (Real.sqrt (m.choose i.val) : ℂ) * v 0 ^ (m - i.val) *
          ((i.val : ℂ) * v 1 ^ (i.val - 1) * (B 1 0 * v 0)) := by
      split_ifs with hi0
      · simp only [cohVec]
        have hch : ((i.val : ℝ) * (m - (i.val - 1 : ℕ) : ℝ)) * (m.choose (i.val - 1) : ℝ) =
            ((i.val : ℝ) ^ 2) * (m.choose i.val : ℝ) := by
          have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m (i.val - 1))
          rw [show i.val - 1 + 1 = i.val by omega] at h
          push_cast at h
          have hsub : ((m - (i.val - 1) : ℕ) : ℝ) = (m : ℝ) - ((i.val - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hsub] at h
          linear_combination -(i.val : ℝ) * h
        have hsq : Real.sqrt ((i.val : ℝ) * (m - ((i.val - 1 : ℕ) : ℝ))) * Real.sqrt (m.choose (i.val - 1)) =
            (i.val : ℝ) * Real.sqrt (m.choose i.val) := by
          rw [← Real.sqrt_mul (by
            have : ((i.val - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i.val - 1 ≤ m)
            have : (0 : ℝ) ≤ (m : ℝ) - ((i.val - 1 : ℕ) : ℝ) := by linarith
            positivity), hch, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
        have hsqC : (Real.sqrt ((i.val : ℝ) * (m - ((i.val - 1 : ℕ) : ℝ))) : ℂ) *
            (Real.sqrt (m.choose (i.val - 1)) : ℂ) =
            (i.val : ℂ) * (Real.sqrt (m.choose i.val) : ℂ) := by
          exact_mod_cast hsq
        have hexp : m - (i.val - 1) = (m - i.val) + 1 := by omega
        rw [hexp, pow_succ]
        linear_combination (B 1 0 * v 0 ^ (m - i.val) * v 0 * v 1 ^ (i.val - 1)) * hsqC
      · have hi_eq : i.val = 0 := by omega
        simp [hi_eq]
    rw [hterm1, hterm2]
    simp only [cohVec]
    have hpow0 : ((m - i.val : ℕ) : ℂ) * v 0 ^ (m - i.val - 1) * v 0 =
        ((m - i.val : ℕ) : ℂ) * v 0 ^ (m - i.val) := by
      cases h : m - i.val with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    have hpow1 : (i.val : ℂ) * v 1 ^ (i.val - 1) * v 1 = (i.val : ℂ) * v 1 ^ i.val := by
      cases h : i.val with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    linear_combination
      -(Real.sqrt (m.choose i.val) : ℂ) * B 0 0 * v 1 ^ i.val * hpow0 -
      (Real.sqrt (m.choose i.val) : ℂ) * B 1 1 * v 0 ^ (m - i.val) * hpow1

private lemma dStdMat_conj (m : ℕ) (g : SU2) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) * dStdMat m B *
      (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      dStdMat m ((g : Matrix (Fin 2) (Fin 2) ℂ) * B * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := g
  have hG1 : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hG2 : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  apply matrix_eq_of_mulVec_cohVec
  intro v
  ext i

  have hd_rhs := dStdMat_hasDerivAt_cohVec m (G * B * Gᴴ) v i
  have hfn_eq : (fun t : ℝ => (stdMat m (1 + (t : ℂ) • (G * B * Gᴴ)) *ᵥ cohVec m v) i) =
      fun t : ℝ => ∑ k : Fin (m + 1), stdMat m G i k *
        (stdMat m (1 + (t : ℂ) • B) *ᵥ cohVec m (Gᴴ *ᵥ v)) k := by
    ext t
    have hconj : 1 + (t : ℂ) • (G * B * Gᴴ) = G * (1 + (t : ℂ) • B) * Gᴴ := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hG1, Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, stdMat_mul, stdMat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      stdMat_mulVec_cohVec, Matrix.mulVec, dotProduct]
  have hd_lhs : HasDerivAt
      (fun t : ℝ => ∑ k : Fin (m + 1), stdMat m G i k *
        (stdMat m (1 + (t : ℂ) • B) *ᵥ cohVec m (Gᴴ *ᵥ v)) k)
      (∑ k : Fin (m + 1), stdMat m G i k * (dStdMat m B *ᵥ cohVec m (Gᴴ *ᵥ v)) k) 0 :=
    HasDerivAt.fun_sum fun k _ => (dStdMat_hasDerivAt_cohVec m B (Gᴴ *ᵥ v) k).const_mul (stdMat m G i k)
  rw [← hfn_eq] at hd_lhs
  have heq := hd_lhs.unique hd_rhs
  rw [← heq, stdMat_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    stdMat_mulVec_cohVec, Matrix.mulVec, dotProduct]

private lemma dStdMat_conjTranspose (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (dStdMat m B)ᴴ = dStdMat m Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, dStdMat, Matrix.of_apply, star_add, apply_ite star,
    star_zero, star_mul', Complex.star_def, Complex.conj_ofReal, map_natCast]
  have h1 : (j = i) ↔ (i = j) := eq_comm
  simp only [h1]
  have h2 (h : j.val = i.val + 1) :
      Real.sqrt ((j.val : ℝ) * ((m : ℝ) - (i.val : ℝ))) =
        Real.sqrt (((m : ℝ) - (i.val : ℝ)) * ((i.val : ℝ) + 1)) := by
    congr 1; rw [h]; push_cast; ring
  have h3 (h : i.val = j.val + 1) :
      Real.sqrt (((m : ℝ) - (j.val : ℝ)) * ((j.val : ℝ) + 1)) =
        Real.sqrt ((i.val : ℝ) * ((m : ℝ) - (j.val : ℝ))) := by
    congr 1; rw [h]; push_cast; ring
  by_cases h_eq : i = j
  · subst h_eq
    have hne : ¬ i.val = i.val + 1 := by omega
    simp only [if_pos rfl, if_neg hne, add_zero]
  · by_cases h_ij : i.val = j.val + 1
    · have h_ji : ¬ j.val = i.val + 1 := by omega
      simp only [if_neg h_eq, if_pos h_ij, if_neg h_ji, h3 h_ij]; ring
    · by_cases h_ji : j.val = i.val + 1
      · simp only [if_neg h_eq, if_neg h_ij, if_pos h_ji, h2 h_ji]; ring
      · simp only [if_neg h_eq, if_neg h_ij, if_neg h_ji]

private lemma dStdMat_map_conj (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (dStdMat m B).map star = dStdMat m (B.map star) := by
  ext i j
  simp only [Matrix.map_apply, dStdMat, Matrix.of_apply, Complex.star_def, map_add, map_mul,
    Complex.conj_ofReal, map_natCast, apply_ite (starRingEnd ℂ), map_zero]

private lemma dStdMat_add (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    dStdMat m (A + B) = dStdMat m A + dStdMat m B := by
  ext i j
  simp only [dStdMat, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma dStdMat_smul (m : ℕ) (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    dStdMat m (c • B) = c • dStdMat m B := by
  ext i j
  simp only [dStdMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private noncomputable def su2OfVec (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(⟨x 0, x 1⟩ : ℂ), (⟨-x 2, x 3⟩ : ℂ); (⟨x 2, x 3⟩ : ℂ), (⟨x 0, -x 1⟩ : ℂ)]

private lemma su2OfVec_mul_conjTranspose (x : EuclideanSpace ℝ (Fin 4)) :
    su2OfVec x * (su2OfVec x)ᴴ = ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [su2OfVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        ← Complex.ofReal_pow] <;> ring)

private lemma su2OfVec_det (x : EuclideanSpace ℝ (Fin 4)) :
    (su2OfVec x).det = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  apply Complex.ext <;> simp [su2OfVec, Matrix.det_fin_two, ← Complex.ofReal_pow] <;> ring

private noncomputable def projSU2 (x : EuclideanSpace ℝ (Fin 4)) : SU2 :=
  if hx : x = 0 then 1
  else ⟨su2OfVec (‖x‖⁻¹ • x), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, su2OfVec_mul_conjTranspose, h1]; simp
    · rw [su2OfVec_det, h1]; simp⟩

private lemma projSU2_continuousOn : ContinuousOn projSU2 {0}ᶜ := by
  have hsub : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 4) => (projSU2 x : Matrix (Fin 2) (Fin 2) ℂ)) {0}ᶜ := by
    have heq : Set.EqOn (fun x : EuclideanSpace ℝ (Fin 4) => (projSU2 x : Matrix (Fin 2) (Fin 2) ℂ))
        (fun x => su2OfVec (‖x‖⁻¹ • x)) {0}ᶜ := fun x hx => by
      simp [projSU2, dif_neg (Set.mem_compl_singleton_iff.mp hx)]
    refine ContinuousOn.congr ?_ heq
    have hsmul : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖⁻¹ • x) {0}ᶜ :=
      (continuous_norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr
        (Set.mem_compl_singleton_iff.mp hx))).smul continuousOn_id
    have hmat : Continuous (fun y : EuclideanSpace ℝ (Fin 4) => su2OfVec y) := by
      apply continuous_matrix; intro i j
      have hcMk (f g : EuclideanSpace ℝ (Fin 4) → ℝ) (hf : Continuous f) (hg : Continuous g) :
          Continuous (fun y => (⟨f y, g y⟩ : ℂ)) := by
        have : (fun y => (⟨f y, g y⟩ : ℂ)) = fun y => (f y : ℂ) + (g y : ℂ) * Complex.I := by
          ext y; apply Complex.ext <;> simp
        rw [this]
        exact (Complex.continuous_ofReal.comp hf).add
          ((Complex.continuous_ofReal.comp hg).mul continuous_const)
      fin_cases i <;> fin_cases j <;>
        exact hcMk _ _
          (by first | exact (EuclideanSpace.proj _).continuous | exact (EuclideanSpace.proj _).continuous.neg)
          (by first | exact (EuclideanSpace.proj _).continuous | exact (EuclideanSpace.proj _).continuous.neg)
    exact hmat.comp_continuousOn hsmul
  exact continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hsub) _)

private lemma projSU2_measurable : Measurable projSU2 := by
  have hopen : IsOpen ({(0 : EuclideanSpace ℝ (Fin 4))}ᶜ) := isClosed_singleton.isOpen_compl
  have hmeas_on : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin 4))}ᶜ) := hopen.measurableSet
  intro s hs
  have hsplit : projSU2 ⁻¹' s = (projSU2 ⁻¹' s ∩ {0}ᶜ) ∪ (projSU2 ⁻¹' s ∩ {0}) := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hsub : Measurable (Set.domRestrict ({(0 : EuclideanSpace ℝ (Fin 4))}ᶜ) projSU2) :=
      (continuousOn_iff_continuous_domRestrict.mp projSU2_continuousOn).measurable
    have heq : projSU2 ⁻¹' s ∩ {0}ᶜ = Subtype.val '' ((Set.domRestrict ({(0 : EuclideanSpace ℝ (Fin 4))}ᶜ) projSU2) ⁻¹' s) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨hx1, hx2⟩ => ⟨x, hx2, hx1, rfl⟩, fun ⟨_, hx2, hx1, h⟩ => h ▸ ⟨hx1, hx2⟩⟩
    rw [heq]
    exact hmeas_on.subtype_image (hsub hs)
  · by_cases h1 : (1 : SU2) ∈ s
    · have : projSU2 ⁻¹' s ∩ {0} = {0} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => h.2, fun h => ⟨by simp [h, projSU2, h1], h⟩⟩
      rw [this]; exact measurableSet_singleton 0
    · have : projSU2 ⁻¹' s ∩ {0} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hx rfl; exact h1 (by simpa [projSU2] using hx)
      rw [this]; exact MeasurableSet.empty

private lemma su2OfVec_injective : Function.Injective su2OfVec := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Complex.re (congrFun (congrFun h 0) 0)
  · exact congrArg Complex.im (congrFun (congrFun h 0) 0)
  · exact congrArg Complex.re (congrFun (congrFun h 1) 0)
  · exact congrArg Complex.im (congrFun (congrFun h 1) 0)

private lemma su2OfVec_add (x y : EuclideanSpace ℝ (Fin 4)) :
    su2OfVec (x + y) = su2OfVec x + su2OfVec y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [su2OfVec] <;> ring)

private lemma su2OfVec_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    su2OfVec (r • x) = (r : ℂ) • su2OfVec x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [su2OfVec] <;> ring)

private noncomputable def leftMulFun (g : SU2) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let P : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) * su2OfVec x
  WithLp.toLp 2 ![(P 0 0).re, (P 0 0).im, (P 1 0).re, (P 1 0).im]

private lemma su2OfVec_leftMulFun (g : SU2) (x : EuclideanSpace ℝ (Fin 4)) :
    su2OfVec (leftMulFun g x) = (g : Matrix (Fin 2) (Fin 2) ℂ) * su2OfVec x := by
  obtain ⟨h11, h01, _⟩ := su2_entries g
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [su2OfVec, leftMulFun]
  · apply Complex.ext <;>
      simp [su2OfVec, leftMulFun, Matrix.mul_apply, Fin.sum_univ_two, h11, h01] <;> ring
  · apply Complex.ext <;> simp [su2OfVec, leftMulFun]
  · apply Complex.ext <;>
      simp [su2OfVec, leftMulFun, Matrix.mul_apply, Fin.sum_univ_two, h11, h01] <;> ring

private noncomputable def leftMulIsometry (g : SU2) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := leftMulFun g
  invFun := leftMulFun g⁻¹
  left_inv x := by
    apply su2OfVec_injective
    rw [su2OfVec_leftMulFun, su2OfVec_leftMulFun, ← Matrix.mul_assoc]
    have h1 : ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      congrArg (fun u : SU2 => (u : Matrix (Fin 2) (Fin 2) ℂ)) (inv_mul_cancel g)
    rw [h1, Matrix.one_mul]
  right_inv x := by
    apply su2OfVec_injective
    rw [su2OfVec_leftMulFun, su2OfVec_leftMulFun, ← Matrix.mul_assoc]
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) * ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      congrArg (fun u : SU2 => (u : Matrix (Fin 2) (Fin 2) ℂ)) (mul_inv_cancel g)
    rw [h1, Matrix.one_mul]
  map_add' x y := by
    apply su2OfVec_injective
    rw [su2OfVec_leftMulFun, su2OfVec_add, su2OfVec_add, su2OfVec_leftMulFun, su2OfVec_leftMulFun,
      Matrix.mul_add]
  map_smul' r x := by
    apply su2OfVec_injective
    rw [RingHom.id_apply, su2OfVec_leftMulFun, su2OfVec_smul, su2OfVec_smul, su2OfVec_leftMulFun,
      Matrix.mul_smul]
  norm_map' x := by
    have hdet : ((‖leftMulFun g x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← su2OfVec_det, su2OfVec_leftMulFun, Matrix.det_mul,
        (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2, one_mul, su2OfVec_det]
    have hsq : ‖leftMulFun g x‖ ^ 2 = ‖x‖ ^ 2 := Complex.ofReal_injective hdet
    change ‖leftMulFun g x‖ = ‖x‖
    nlinarith [norm_nonneg (leftMulFun g x), norm_nonneg x]

private lemma projSU2_leftMulIsometry (g : SU2) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    projSU2 (leftMulIsometry g x) = g * projSU2 x := by
  have hgx : leftMulIsometry g x ≠ 0 := by
    intro h0; exact hx ((leftMulIsometry g).injective (by simpa using h0))
  apply Subtype.ext
  have hcoe (a b : SU2) : ((a * b : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (a : Matrix (Fin 2) (Fin 2) ℂ) * (b : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hcoe]
  simp only [projSU2, dif_neg hx, dif_neg hgx]
  rw [(leftMulIsometry g).norm_map, ← (leftMulIsometry g).map_smul]
  exact su2OfVec_leftMulFun g (‖x‖⁻¹ • x)

private lemma su2_compactSpace : CompactSpace SU2 := by
  refine ⟨?_⟩
  have hsurj : (Set.univ : Set SU2) = projSU2 '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    ext g
    simp only [Set.mem_univ, Set.mem_image, Metric.mem_sphere, dist_zero_right, true_iff]
    let M : Matrix (Fin 2) (Fin 2) ℂ := g
    obtain ⟨h11, h01, hnorm⟩ := su2_entries g
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(M 0 0).re, (M 0 0).im, (M 1 0).re, (M 1 0).im]
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [x, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        have hc (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        linear_combination hc (M 0 0) + hc (M 1 0) + hnorm
      nlinarith [norm_nonneg x]
    have hx_ne : x ≠ 0 := fun h => by rw [h, norm_zero] at hx_norm; norm_num at hx_norm
    refine ⟨x, hx_norm, ?_⟩
    apply Subtype.ext
    simp only [projSU2, dif_neg hx_ne, hx_norm, inv_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [su2OfVec, x, M]
    · apply Complex.ext <;> simp [su2OfVec, x, M, h01]
    · apply Complex.ext <;> simp [su2OfVec, x, M]
    · apply Complex.ext <;> simp [su2OfVec, x, M, h11]
  rw [hsurj]
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).image_of_continuousOn
    (projSU2_continuousOn.mono ?_)
  intro x hx
  simp only [Metric.mem_sphere, dist_zero_right] at hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h0; rw [h0, norm_zero] at hx; norm_num at hx

private lemma su2_isTopologicalGroup : IsTopologicalGroup SU2 := by
  have hmul : Continuous (fun p : SU2 × SU2 => p.1 * p.2) := by
    apply Continuous.subtype_mk
    have h1 : Continuous (fun p : SU2 × SU2 => (p.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : SU2 × SU2 => (p.2 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val.comp continuous_snd
    exact h1.mul h2
  have hinv : Continuous (fun g : SU2 => g⁻¹) := by
    apply Continuous.subtype_mk
    apply continuous_matrix; intro i j
    exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))
  exact { continuous_mul := hmul, continuous_inv := hinv }

private noncomputable def ballVol : ENNReal :=
  volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)

private lemma ballVol_pos : 0 < ballVol :=
  Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin 4)) zero_lt_one

private lemma ballVol_lt_top : ballVol < ⊤ :=
  measure_closedBall_lt_top

private noncomputable def muBall : Measure (EuclideanSpace ℝ (Fin 4)) :=
  ballVol⁻¹ • volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)

private noncomputable def mu0 : Measure SU2 :=
  muBall.map projSU2

private lemma muBall_isProbabilityMeasure : IsProbabilityMeasure muBall := by
  refine ⟨?_⟩
  simp only [muBall, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel ballVol_pos.ne' ballVol_lt_top.ne

private lemma mu0_isProbabilityMeasure : IsProbabilityMeasure mu0 := by
  haveI := muBall_isProbabilityMeasure
  exact Measure.isProbabilityMeasure_map projSU2_measurable.aemeasurable

private lemma mu0_isMulLeftInvariant : Measure.IsMulLeftInvariant mu0 := by
  haveI := su2_isTopologicalGroup
  refine ⟨fun g => ?_⟩
  have hL_meas : Measurable (fun h : SU2 => g * h) := (continuous_mul_left g).measurable
  have h1 : mu0.map (fun h => g * h) = muBall.map ((fun h => g * h) ∘ projSU2) :=
    Measure.map_map hL_meas projSU2_measurable
  have hzero : muBall ({(0 : EuclideanSpace ℝ (Fin 4))} : Set _) = 0 := by
    simp [muBall, Measure.restrict_apply, measure_singleton]
  have hae : ((fun h => g * h) ∘ projSU2) =ᵐ[muBall] (projSU2 ∘ leftMulIsometry g) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hzero
    simp only [Set.mem_setOf_eq, Function.comp_apply] at hx
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact hx (projSU2_leftMulIsometry g hne).symm
  have h2 : muBall.map ((fun h => g * h) ∘ projSU2) = muBall.map (projSU2 ∘ leftMulIsometry g) :=
    Measure.map_congr hae
  have h3 : muBall.map (projSU2 ∘ leftMulIsometry g) =
      (muBall.map (leftMulIsometry g)).map projSU2 :=
    (Measure.map_map projSU2_measurable (leftMulIsometry g).continuous.measurable).symm
  have hball_inv : muBall.map (leftMulIsometry g) = muBall := by
    have hmp : MeasurePreserving (leftMulIsometry g) volume volume :=
      (leftMulIsometry g).measurePreserving
    ext s hs
    rw [Measure.map_apply (leftMulIsometry g).continuous.measurable hs]
    simp only [muBall, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs, Measure.restrict_apply ((leftMulIsometry g).continuous.measurable hs)]
    congr 1
    have hpre : (leftMulIsometry g) ⁻¹' (s ∩ Metric.closedBall 0 1) =
        (leftMulIsometry g) ⁻¹' s ∩ Metric.closedBall 0 1 := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [← hpre, hmp.measure_preimage (hs.inter measurableSet_closedBall).nullMeasurableSet]
  rw [h1, h2, h3, hball_inv]
  rfl

private lemma haar_eq_mu0 (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = mu0 := by
  have : CompactSpace SU2 := su2_compactSpace
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  have : SecondCountableTopology SU2 :=
    TopologicalSpace.secondCountableTopology_induced SU2 (Fin 2 → Fin 2 → ℂ)
      (fun g => (g : Matrix (Fin 2) (Fin 2) ℂ))
  have : IsProbabilityMeasure mu0 := mu0_isProbabilityMeasure
  have : Measure.IsMulLeftInvariant mu0 := mu0_isMulLeftInvariant
  have hsmul : mu0 = Measure.haarScalarFactor mu0 μ • μ := Measure.isMulLeftInvariant_eq_smul mu0 μ
  have h1 : Measure.haarScalarFactor mu0 μ = 1 := by
    have hu := congrArg (fun m : Measure SU2 => m Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    exact ENNReal.coe_injective hu.symm
  rw [hsmul, h1, one_smul]

private noncomputable def ynorm (y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)

private lemma ynorm_nonneg (y : Fin 3 → ℝ) : 0 ≤ ynorm y := Real.sqrt_nonneg _

private lemma ynorm_pos_of_ne_zero {y : Fin 3 → ℝ} (hy : y ≠ 0) : 0 < ynorm y := by
  unfold ynorm
  apply Real.sqrt_pos.mpr
  by_contra hle
  push Not at hle
  apply hy; ext i
  match i with
  | 0 => simp only [Pi.zero_apply]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  | 1 => simp only [Pi.zero_apply]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  | 2 => simp only [Pi.zero_apply]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

private lemma ynorm_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (y : Fin 3 → ℝ) :
    ynorm (r • y) = r * ynorm y := by
  unfold ynorm
  have h1 : (r * y 0) ^ 2 + (r * y 1) ^ 2 + (r * y 2) ^ 2 =
      r ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by ring
  simp only [Pi.smul_apply, smul_eq_mul, h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private lemma ynorm_continuous : Continuous ynorm := by
  unfold ynorm
  exact Real.continuous_sqrt.comp
    ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2))

private lemma weyl_class_integral (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (f : SU2 → ℂ) (hf : Continuous f)
    (hconj : ∀ h g : SU2, f (h⁻¹ * g * h) = f g) :
    ∫ g, f g ∂μ =
      ((2 / Real.pi : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, ((Real.sin θ ^ 2 : ℝ) : ℂ) * f (diagTorus θ) := by
  haveI := su2_compactSpace

  let C3 : ℝ := ∫ u : Fin 3 → ℝ, if ynorm u ≤ 1 then ynorm u else 0
  have hprop : ∀ F : SU2 → ℂ, Continuous F → (∀ h g : SU2, F (h⁻¹ * g * h) = F g) →
      ∫ g, F g ∂μ = ((ballVol.toReal⁻¹ * C3 : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ) := by
    intro F hF hFconj
    rw [haar_eq_mu0 μ]

    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ g : SU2, ‖F g‖ ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun g => (hM g (Set.mem_univ g)).trans (le_max_left _ _)⟩
    obtain ⟨MF, hMF0, hMF⟩ := hbdd

    have hint_map : ∫ g, F g ∂mu0 =
        ballVol.toReal⁻¹ • ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, F (projSU2 x) := by
      rw [mu0, integral_map projSU2_measurable.aemeasurable hF.aestronglyMeasurable]
      simp only [muBall, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rw [hint_map]

    let e4 : EuclideanSpace ℝ (Fin 4) ≃ᵐ ℝ × (Fin 3 → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
    have he4 : MeasurePreserving e4 volume (volume.prod volume) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
    have he4_norm_sq (p : ℝ × (Fin 3 → ℝ)) : ‖e4.symm p‖ ^ 2 = p.1 ^ 2 + ynorm p.2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0 : (e4.symm p) 0 = p.1 := by simp [e4]
      have h1 : (e4.symm p) 1 = p.2 0 := by simp [e4]
      have h2 : (e4.symm p) 2 = p.2 1 := by
        simp only [e4, MeasurableEquiv.trans_symm, MeasurableEquiv.coe_trans, Function.comp_apply,
          MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 p.1 p.2 1
      have h3 : (e4.symm p) 3 = p.2 2 := by
        simp only [e4, MeasurableEquiv.trans_symm, MeasurableEquiv.coe_trans, Function.comp_apply,
          MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 p.1 p.2 2
      simp only [h0, h1, h2, h3, Real.norm_eq_abs, sq_abs, ynorm,
        Real.sq_sqrt (by positivity : 0 ≤ p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)]
      ring
    have he4_coord0 (p : ℝ × (Fin 3 → ℝ)) : (e4.symm p) 0 = p.1 := by
      simp [e4]
    let g_class : ℝ → ℂ := fun s => F (diagTorus (Real.arccos (s / Real.sqrt (1 + s ^ 2))))
    have hg_cont : Continuous g_class := by
      have hdiag_cont : Continuous diagTorus := by
        apply Continuous.subtype_mk
        apply continuous_matrix; intro i j
        fin_cases i <;> fin_cases j <;> simp [diagTorus]
        · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)
        · exact continuous_const
        · exact continuous_const
        · exact Complex.continuous_exp.comp (((Complex.continuous_ofReal).mul continuous_const).neg)
      have hdiv_cont : Continuous (fun s : ℝ => s / Real.sqrt (1 + s ^ 2)) :=
        continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
          (fun s => (Real.sqrt_pos.mpr (by positivity)).ne')
      exact hF.comp (hdiag_cont.comp (Real.continuous_arccos.comp hdiv_cont))
    have hg_bdd : ∀ s : ℝ, ‖g_class s‖ ≤ MF := fun s => hMF _

    let F_raw : ℝ × (Fin 3 → ℝ) → ℂ :=
      Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (F ∘ projSU2) ∘ e4.symm
    have hF_ind_int : Integrable
        (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (F ∘ projSU2)) volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) < ⊤ := ballVol_lt_top
      haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
        ⟨by simp [hfin]⟩
      exact Integrable.of_bound ((hF.measurable.comp projSU2_measurable).aestronglyMeasurable) MF
        (ae_of_all _ fun x => hMF _)
    have hF_raw_int : Integrable F_raw (volume.prod volume) :=
      he4.symm.integrable_comp_of_integrable hF_ind_int
    have hstep1 : (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, F (projSU2 x)) =
        ∫ y : Fin 3 → ℝ, ∫ x0 : ℝ, F_raw (x0, y) := by
      rw [← integral_indicator measurableSet_closedBall]
      have hcomp := he4.symm.integral_comp' (g := Set.indicator (Metric.closedBall 0 1) (F ∘ projSU2))
      exact hcomp.symm.trans (integral_prod_symm F_raw hF_raw_int)

    let H : ℝ × (Fin 3 → ℝ) → ℂ := fun p =>
      if ynorm p.2 ≤ (Real.sqrt (1 + p.1 ^ 2))⁻¹ then (ynorm p.2 : ℝ) • g_class p.1 else 0
    have hinner_eq : ∀ y : Fin 3 → ℝ, y ≠ 0 →
        (∫ x0 : ℝ, F_raw (x0, y)) = ∫ s : ℝ, H (s, y) := by
      intro y hy
      have hr : 0 < ynorm y := ynorm_pos_of_ne_zero hy
      have hsub := Measure.integral_comp_mul_left (fun x0 : ℝ => F_raw (x0, y)) (ynorm y)
      rw [abs_inv, abs_of_pos hr] at hsub
      have h1 : (∫ x0 : ℝ, F_raw (x0, y)) = ynorm y • ∫ s : ℝ, F_raw (ynorm y * s, y) := by
        rw [hsub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [h1, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      have hnorm_eq : ‖e4.symm (ynorm y * s, y)‖ = ynorm y * Real.sqrt (1 + s ^ 2) := by
        have hsq : ‖e4.symm (ynorm y * s, y)‖ ^ 2 = (ynorm y * Real.sqrt (1 + s ^ 2)) ^ 2 := by
          rw [he4_norm_sq]; dsimp only
          rw [mul_pow (ynorm y) (Real.sqrt _), Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]; ring
        nlinarith [norm_nonneg (e4.symm (ynorm y * s, y)),
          mul_nonneg hr.le (Real.sqrt_nonneg (1 + s ^ 2))]
      have hne0 : e4.symm (ynorm y * s, y) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        rw [norm_zero, hnorm_eq] at this
        have hpos : 0 < ynorm y * Real.sqrt (1 + s ^ 2) := mul_pos hr (Real.sqrt_pos.mpr (by positivity))
        linarith
      have hball_iff : e4.symm (ynorm y * s, y) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
          ynorm y ≤ (Real.sqrt (1 + s ^ 2))⁻¹ := by
        simp only [Metric.mem_closedBall, dist_zero_right, hnorm_eq]
        have hspos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        constructor
        · intro h
          have h1 : ynorm y ≤ 1 / Real.sqrt (1 + s ^ 2) := (le_div_iff₀ hspos).mpr h
          rwa [one_div] at h1
        · intro h
          have h1 := mul_le_mul_of_nonneg_right h hspos.le
          rwa [inv_mul_cancel₀ hspos.ne'] at h1
      dsimp only [F_raw, H, Function.comp_apply]
      by_cases hmem : ynorm y ≤ (Real.sqrt (1 + s ^ 2))⁻¹
      · rw [if_pos hmem, Set.indicator_of_mem (hball_iff.mpr hmem)]
        congr 1
        dsimp only [Function.comp_apply]
        obtain ⟨h, hh⟩ := su2_conj_diag (projSU2 (e4.symm (ynorm y * s, y)))
        rw [← hFconj h, hh]
        have h00 : (((projSU2 (e4.symm (ynorm y * s, y))) : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re =
            s / Real.sqrt (1 + s ^ 2) := by
          simp only [projSU2, dif_neg hne0, su2OfVec, Matrix.of_apply, Matrix.cons_val_zero,
            PiLp.smul_apply, smul_eq_mul, he4_coord0, hnorm_eq]
          have hspos : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hrne : ynorm y ≠ 0 := hr.ne'
          field_simp [hspos, hrne]
        rw [h00]
      · rw [if_neg hmem, Set.indicator_of_notMem (fun h => hmem (hball_iff.mp h)), smul_zero]

    have hscale3 : ∀ R : ℝ, 0 < R →
        (∫ y : Fin 3 → ℝ, if ynorm y ≤ R then ynorm y else 0) = R ^ 4 * C3 := by
      intro R hR
      have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin 3 → ℝ)))
        (fun y : Fin 3 → ℝ => if ynorm y ≤ R then ynorm y else 0) R (hR := hR.le)
      simp only [Module.finrank_fin_fun, smul_eq_mul] at h1
      have h2 : (∫ y : Fin 3 → ℝ, if ynorm (R • y) ≤ R then ynorm (R • y) else 0) = R * C3 := by
        have heq : (fun y : Fin 3 → ℝ => if ynorm (R • y) ≤ R then ynorm (R • y) else 0) =
            fun y => R * (if ynorm y ≤ 1 then ynorm y else 0) := by
          ext y
          rw [ynorm_smul_of_nonneg hR.le]
          by_cases hy : ynorm y ≤ 1
          · rw [if_pos (by nlinarith), if_pos hy]
          · rw [if_neg (by nlinarith), if_neg hy, mul_zero]
        rw [heq, integral_const_mul]
      rw [h2] at h1
      have hmul : (R ^ 3)⁻¹ * (∫ y : Fin 3 → ℝ, if ynorm y ≤ R then ynorm y else 0) = R * C3 := h1.symm
      have h3 := congrArg (fun z => R ^ 3 * z) hmul
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hR.ne'), one_mul] at h3
      rw [h3]; ring
    have hball3_int : ∀ R : ℝ, 0 < R →
        Integrable (fun y : Fin 3 → ℝ => if ynorm y ≤ R then ynorm y else 0) volume := by
      intro R hR
      have hset : {u : Fin 3 → ℝ | ynorm u ≤ R} ⊆ Metric.closedBall (0 : Fin 3 → ℝ) R := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
        intro i
        have hu' : ynorm u ≤ R := hu
        have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ R ^ 2 := by
          have hle : ynorm u ^ 2 ≤ R ^ 2 := by nlinarith [ynorm_nonneg u, hu']
          rwa [ynorm, Real.sq_sqrt (by positivity)] at hle
        rw [Real.norm_eq_abs, abs_le]
        match i with
        | 0 => exact ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)],
                      by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]⟩
        | 1 => exact ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)],
                      by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]⟩
        | 2 => exact ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)],
                      by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]⟩
      have hfin : volume (Metric.closedBall (0 : Fin 3 → ℝ) R) < ⊤ := measure_closedBall_lt_top
      have hmeas : Measurable (fun u : Fin 3 → ℝ => if ynorm u ≤ R then ynorm u else 0) :=
        Measurable.ite (measurableSet_le ynorm_continuous.measurable measurable_const)
          ynorm_continuous.measurable measurable_const
      refine Integrable.mono' ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (C := R) (hs := hfin.ne))) hmeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
      by_cases hu : ynorm u ≤ R
      · rw [if_pos hu, Real.norm_of_nonneg (ynorm_nonneg u), Set.indicator_of_mem (hset hu)]; exact hu
      · rw [if_neg hu, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hR.le) u

    have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
      have hset : MeasurableSet {p : ℝ × (Fin 3 → ℝ) | ynorm p.2 ≤ (Real.sqrt (1 + p.1 ^ 2))⁻¹} :=
        measurableSet_le (ynorm_continuous.comp continuous_snd).measurable
          ((Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2))).inv₀
            (fun p => (Real.sqrt_pos.mpr (by linarith [sq_nonneg p.1] : (0 : ℝ) < 1 + p.1 ^ 2)).ne')).measurable
      have hf1 : Measurable (fun p : ℝ × (Fin 3 → ℝ) => (ynorm p.2 : ℝ) • g_class p.1) :=
        (ynorm_continuous.comp continuous_snd).measurable.smul (hg_cont.comp continuous_fst).measurable
      exact (Measurable.ite hset hf1 measurable_const).aestronglyMeasurable
    have hH_int : Integrable H (volume.prod volume) := by
      rw [integrable_prod_iff hH_meas]
      refine ⟨ae_of_all _ fun s => ?_, ?_⟩
      · have hR : 0 < (Real.sqrt (1 + s ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
        have hdom_int : Integrable (fun y : Fin 3 → ℝ =>
            (if ynorm y ≤ (Real.sqrt (1 + s ^ 2))⁻¹ then ynorm y else 0) * MF) volume :=
          (hball3_int _ hR).mul_const MF
        have hm_s : Measurable (fun y : Fin 3 → ℝ => H (s, y)) := by
          dsimp only [H]
          exact Measurable.ite (measurableSet_le ynorm_continuous.measurable measurable_const)
            (ynorm_continuous.measurable.smul measurable_const) measurable_const
        refine hdom_int.mono' hm_s.aestronglyMeasurable (ae_of_all _ fun y => ?_)
        dsimp only [H]
        split_ifs with hy
        · rw [norm_smul, Real.norm_of_nonneg (ynorm_nonneg y)]
          exact mul_le_mul_of_nonneg_left (hg_bdd s) (ynorm_nonneg y)
        · rw [norm_zero, zero_mul]
      · have hC3_nn : 0 ≤ C3 := integral_nonneg fun u => by split_ifs <;> [exact ynorm_nonneg u; exact le_rfl]
        have hdom : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹ * (C3 * MF)) volume :=
          integrable_inv_one_add_sq.mul_const (C3 * MF)
        refine hdom.mono' (hH_meas.norm.integral_prod_right') (ae_of_all _ fun s => ?_)
        have hR : 0 < (Real.sqrt (1 + s ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
        rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
        have hpt : (∫ y : Fin 3 → ℝ, ‖H (s, y)‖) ≤
            ∫ y : Fin 3 → ℝ, (if ynorm y ≤ (Real.sqrt (1 + s ^ 2))⁻¹ then ynorm y else 0) * MF := by
          have hsc : Integrable (fun y : Fin 3 → ℝ =>
              (if ynorm y ≤ (Real.sqrt (1 + s ^ 2))⁻¹ then ynorm y else 0) * MF) volume :=
            (hball3_int _ hR).mul_const MF
          have hm_s : AEStronglyMeasurable (fun y : Fin 3 → ℝ => ‖H (s, y)‖) volume := by
            have hm0 : Measurable (fun y : Fin 3 → ℝ => H (s, y)) := by
              dsimp only [H]
              exact Measurable.ite (measurableSet_le ynorm_continuous.measurable measurable_const)
                (ynorm_continuous.measurable.smul measurable_const) measurable_const
            exact hm0.norm.aestronglyMeasurable
          have hint_s : Integrable (fun y : Fin 3 → ℝ => ‖H (s, y)‖) volume :=
            hsc.mono' hm_s (ae_of_all _ fun y => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              dsimp only [H]; split_ifs
              · rw [norm_smul, Real.norm_of_nonneg (ynorm_nonneg y)]
                exact mul_le_mul_of_nonneg_left (hg_bdd s) (ynorm_nonneg y)
              · rw [norm_zero, zero_mul])
          refine integral_mono hint_s hsc fun y => ?_
          dsimp only [H]; split_ifs
          · rw [norm_smul, Real.norm_of_nonneg (ynorm_nonneg y)]
            exact mul_le_mul_of_nonneg_left (hg_bdd s) (ynorm_nonneg y)
          · rw [norm_zero, zero_mul]
        refine hpt.trans ?_
        rw [integral_mul_const, hscale3 _ hR]
        have hpow4 : ((Real.sqrt (1 + s ^ 2))⁻¹) ^ 4 = ((1 + s ^ 2)⁻¹) ^ 2 := by
          rw [inv_pow, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
            Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
        rw [hpow4]
        have hle1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
        have hsqle : ((1 + s ^ 2)⁻¹) ^ 2 ≤ (1 + s ^ 2)⁻¹ := by
          nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)]
        have hnn : 0 ≤ C3 * MF := mul_nonneg hC3_nn hMF0
        nlinarith

    have hstep2 : (∫ y : Fin 3 → ℝ, ∫ x0 : ℝ, F_raw (x0, y)) =
        C3 • ∫ s : ℝ, ((1 + s ^ 2)⁻¹ ^ 2 : ℝ) • g_class s := by
      have hae_y : (fun y : Fin 3 → ℝ => ∫ x0 : ℝ, F_raw (x0, y)) =ᵐ[volume]
          fun y : Fin 3 → ℝ => ∫ s : ℝ, H (s, y) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun y hy => ?_) (measure_singleton (0 : Fin 3 → ℝ))
        simp only [Set.mem_setOf_eq] at hy
        simp only [Set.mem_singleton_iff]
        by_contra hne; exact hy (hinner_eq y hne)
      rw [integral_congr_ae hae_y, ← integral_prod_symm H hH_int, integral_prod H hH_int]
      have hinner_s : ∀ s : ℝ, (∫ y : Fin 3 → ℝ, H (s, y)) =
          C3 • (((1 + s ^ 2)⁻¹ ^ 2 : ℝ) • g_class s) := by
        intro s
        have hR : 0 < (Real.sqrt (1 + s ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
        have heq : (fun y : Fin 3 → ℝ => H (s, y)) =
            fun y => (if ynorm y ≤ (Real.sqrt (1 + s ^ 2))⁻¹ then ynorm y else 0) • g_class s := by
          ext y; dsimp only [H]; split_ifs <;> simp
        rw [heq, integral_smul_const, hscale3 _ hR]
        have hpow4 : ((Real.sqrt (1 + s ^ 2))⁻¹) ^ 4 = ((1 + s ^ 2)⁻¹) ^ 2 := by
          rw [inv_pow, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
            Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
        rw [hpow4, smul_smul, mul_comm]
      simp_rw [hinner_s]
      rw [integral_smul]

    have hstep3 : (∫ s : ℝ, ((1 + s ^ 2)⁻¹ ^ 2 : ℝ) • g_class s) =
        ∫ θ in (0 : ℝ)..Real.pi, ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ) := by
      let ψ : ℝ → ℂ := fun s => ((1 + s ^ 2)⁻¹ ^ 2 : ℝ) • g_class s
      have hψ_cont : Continuous ψ :=
        ((continuous_const.add (continuous_id.pow 2)).inv₀
          (fun s => (by linarith [sq_nonneg s] : (0 : ℝ) < 1 + s ^ 2).ne')).pow 2
          |>.smul hg_cont
      have hψ_int : Integrable ψ volume := by
        refine (integrable_inv_one_add_sq.mul_const MF).mono' hψ_cont.aestronglyMeasurable
          (ae_of_all _ fun s => ?_)
        dsimp only [ψ]
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        have hle1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
        have hsqle : ((1 + s ^ 2)⁻¹) ^ 2 ≤ (1 + s ^ 2)⁻¹ := by
          nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)]
        calc ((1 + s ^ 2)⁻¹) ^ 2 * ‖g_class s‖
            ≤ ((1 + s ^ 2)⁻¹) ^ 2 * MF := mul_le_mul_of_nonneg_left (hg_bdd s) (sq_nonneg _)
          _ ≤ (1 + s ^ 2)⁻¹ * MF := mul_le_mul_of_nonneg_right hsqle hMF0

      have heps : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
          (∫ s in (-(Real.cos ε / Real.sin ε))..(Real.cos ε / Real.sin ε), ψ s) =
            ∫ θ in ε..(Real.pi - ε), ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ) := by
        intro ε hε0 hεpi
        have hle : ε ≤ Real.pi - ε := by linarith
        let φ : ℝ → ℝ := fun θ => Real.cos θ / Real.sin θ
        have hsin_pos : ∀ θ ∈ Set.uIcc ε (Real.pi - ε), 0 < Real.sin θ := fun θ hθ => by
          rw [Set.uIcc_of_le hle] at hθ
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
        have hderiv : ∀ θ ∈ Set.uIcc ε (Real.pi - ε),
            HasDerivAt φ (-(Real.sin θ ^ 2)⁻¹) θ := fun θ hθ => by
          have hs := (hsin_pos θ hθ).ne'
          have h1 := (Real.hasDerivAt_cos θ).fun_div (Real.hasDerivAt_sin θ) hs
          refine h1.congr_deriv ?_
          have hcs := Real.cos_sq_add_sin_sq θ
          rw [← one_div]
          field_simp [hs]
          linarith
        have hdcont : ContinuousOn (fun θ => -(Real.sin θ ^ 2)⁻¹) (Set.uIcc ε (Real.pi - ε)) :=
          ((Real.continuous_sin.continuousOn.pow 2).inv₀
            (fun θ hθ => pow_ne_zero 2 (hsin_pos θ hθ).ne')).neg
        have hsub := intervalIntegral.integral_deriv_smul_comp hderiv hdcont hψ_cont
        have hφ1 : φ (Real.pi - ε) = -(Real.cos ε / Real.sin ε) := by
          dsimp [φ]; rw [Real.cos_pi_sub, Real.sin_pi_sub, neg_div]
        rw [hφ1, intervalIntegral.integral_symm (-(Real.cos ε / Real.sin ε)) (φ ε)] at hsub
        have hneg := congrArg Neg.neg hsub
        simp only [neg_neg, ← intervalIntegral.integral_neg] at hneg
        rw [← hneg]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        have hθ' : θ ∈ Set.Icc ε (Real.pi - ε) := by rwa [Set.uIcc_of_le hle] at hθ
        have hs : 0 < Real.sin θ := hsin_pos θ hθ
        have h1p : 1 + φ θ ^ 2 = (Real.sin θ ^ 2)⁻¹ := by
          dsimp [φ]
          have hcs := Real.cos_sq_add_sin_sq θ
          have hsne := hs.ne'
          rw [div_pow]
          field_simp [hsne]
          linarith
        have hsq : Real.sqrt (1 + φ θ ^ 2) = (Real.sin θ)⁻¹ := by
          rw [h1p, Real.sqrt_inv, Real.sqrt_sq hs.le]
        have hquot : φ θ / Real.sqrt (1 + φ θ ^ 2) = Real.cos θ := by
          dsimp [φ]; rw [hsq]; field_simp [hs.ne']
        have harc : Real.arccos (φ θ / Real.sqrt (1 + φ θ ^ 2)) = θ := by
          rw [hquot]
          exact Real.arccos_cos (by linarith [hθ'.1]) (by linarith [hθ'.2])
        dsimp only [Function.comp_apply, ψ, g_class]
        rw [harc, h1p, inv_inv, ← neg_smul, neg_neg, smul_smul, Complex.real_smul]
        congr 1; norm_cast
        have hsne := hs.ne'
        field_simp [hsne]

      have htend_top : Filter.Tendsto (fun ε : ℝ => Real.cos ε / Real.sin ε)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        have hcos0 : Filter.Tendsto Real.cos (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa using (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hsin0 : Filter.Tendsto Real.sin (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos), self_mem_nhdsWithin] with ε hpi h0
          exact Real.sin_pos_of_pos_of_lt_pi h0 hpi
        have hinv : Filter.Tendsto (fun ε => (Real.sin ε)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
          tendsto_inv_nhdsGT_zero.comp hsin0
        have heq : (fun ε => Real.cos ε / Real.sin ε) = fun ε => Real.cos ε * (Real.sin ε)⁻¹ := by
          ext ε; rw [div_eq_mul_inv]
        rw [heq]
        exact Filter.Tendsto.pos_mul_atTop zero_lt_one hcos0 hinv
      have htend_bot : Filter.Tendsto (fun ε : ℝ => -(Real.cos ε / Real.sin ε))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp htend_top
      have hlimL := intervalIntegral_tendsto_integral hψ_int htend_bot htend_top
      have hdiag_cont : Continuous (fun θ : ℝ => ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ)) := by
        have h1 : Continuous diagTorus := by
          apply Continuous.subtype_mk
          apply continuous_matrix; intro i j
          fin_cases i <;> fin_cases j <;> simp
          · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)
          · exact continuous_const
          · exact continuous_const
          · exact Complex.continuous_exp.comp (((Complex.continuous_ofReal).mul continuous_const).neg)
        exact (Complex.continuous_ofReal.comp (Real.continuous_sin.pow 2)).mul (hF.comp h1)
      have hlimR : Filter.Tendsto
          (fun ε : ℝ => ∫ θ in ε..(Real.pi - ε), ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ θ in (0 : ℝ)..Real.pi, ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ))) := by
        let G : ℝ → ℂ := fun b => ∫ θ in (0 : ℝ)..b, ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ)
        have hG_cont : Continuous G :=
          intervalIntegral.continuous_primitive (fun a b => hdiag_cont.intervalIntegrable a b) 0
        have hsplit : ∀ ε : ℝ,
            (∫ θ in ε..(Real.pi - ε), ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ)) =
              G (Real.pi - ε) - G ε := by
          intro ε
          have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hdiag_cont.intervalIntegrable 0 ε) (hdiag_cont.intervalIntegrable ε (Real.pi - ε))
          change G ε + (∫ θ in ε..(Real.pi - ε), ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ)) =
            G (Real.pi - ε) at h
          linear_combination h
        simp_rw [hsplit]
        have h0_tend : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          Filter.tendsto_id.mono_left nhdsWithin_le_nhds
        have hpi_tend : Filter.Tendsto (fun ε : ℝ => Real.pi - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
          simpa using tendsto_const_nhds.sub h0_tend
        have hG0 : G 0 = 0 := by simp [G]
        simpa [G, hG0] using (hG_cont.continuousAt.tendsto.comp hpi_tend).sub
          (hG_cont.continuousAt.tendsto.comp h0_tend)
      have hev : (fun ε : ℝ => ∫ s in (-(Real.cos ε / Real.sin ε))..(Real.cos ε / Real.sin ε), ψ s)
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun ε : ℝ => ∫ θ in ε..(Real.pi - ε), ((Real.sin θ ^ 2 : ℝ) : ℂ) * F (diagTorus θ)) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos Real.pi_pos)),
          self_mem_nhdsWithin] with ε hpi h0
        exact heps ε h0 hpi
      exact tendsto_nhds_unique (hlimL.congr' hev) hlimR
    rw [hstep1, hstep2, hstep3, smul_smul, Complex.real_smul]

  have h1 := hprop (fun _ => (1 : ℂ)) continuous_const (fun _ _ => rfl)
  have hsin2 : (∫ θ in (0 : ℝ)..Real.pi, ((Real.sin θ ^ 2 : ℝ) : ℂ) * 1) = ((Real.pi / 2 : ℝ) : ℂ) := by
    simp only [mul_one, intervalIntegral.integral_ofReal]
    congr 1
    rw [integral_sin_sq]
    simp
  rw [integral_const, probReal_univ, one_smul, hsin2] at h1
  have hconst : ballVol.toReal⁻¹ * C3 = 2 / Real.pi := by
    have h1R : 1 = (ballVol.toReal⁻¹ * C3) * (Real.pi / 2) := by
      exact_mod_cast h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at h1R ⊢
    linarith
  rw [hprop f hf hconj, hconst]

private lemma chi_orthonormal (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (m k : ℕ) :
    ∫ g, chi m g * star (chi k g) ∂μ = if m = k then 1 else 0 := by
  have hcont : Continuous (fun g : SU2 => chi m g * star (chi k g)) :=
    (chi_continuous m).mul (continuous_star.comp (chi_continuous k))
  have hconj : ∀ h g : SU2, chi m (h⁻¹ * g * h) * star (chi k (h⁻¹ * g * h)) =
      chi m g * star (chi k g) := fun h g => by rw [chi_conj, chi_conj]
  rw [weyl_class_integral μ _ hcont hconj]
  have hintegrand : ∀ θ : ℝ,
      ((Real.sin θ ^ 2 : ℝ) : ℂ) * (chi m (diagTorus θ) * star (chi k (diagTorus θ))) =
        ((Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    intro θ
    rw [chi_star, Complex.ofReal_pow, Complex.ofReal_mul, sq]
    calc (Real.sin θ : ℂ) * (Real.sin θ : ℂ) * (chi m (diagTorus θ) * chi k (diagTorus θ))
        = (chi m (diagTorus θ) * (Real.sin θ : ℂ)) * (chi k (diagTorus θ) * (Real.sin θ : ℂ)) := by ring
      _ = _ := by rw [chi_diagTorus_mul_sin, chi_diagTorus_mul_sin]
  simp_rw [hintegrand, intervalIntegral.integral_ofReal]
  have hcos_int : ∀ n : ℤ, (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ)) =
      if n = 0 then Real.pi else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn]
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x => Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ := by
        intro θ _
        have h1 := ((hasDerivAt_id θ).const_mul (n : ℝ)).sin.div_const (n : ℝ)
        refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
        dsimp only [id_eq]; field_simp [hnR]
      have hcos_intable : IntervalIntegrable (fun x : ℝ => Real.cos ((n : ℝ) * x)) volume 0 Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcos_intable]
      have hsin_pi : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
      simp [hsin_pi]
  have hsin_prod : (fun θ : ℝ => Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) =
      fun θ => (Real.cos ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) -
        Real.cos ((((m + k + 2 : ℤ) : ℤ) : ℝ) * θ)) / 2 := by
    ext θ
    have h1 : (((m + 1 : ℕ) : ℝ) * θ) - (((k + 1 : ℕ) : ℝ) * θ) =
        (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    have h2 : (((m + 1 : ℕ) : ℝ) * θ) + (((k + 1 : ℕ) : ℝ) * θ) =
        (((m + k + 2 : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    rw [← h1, ← h2]
    linarith [Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) (((k + 1 : ℕ) : ℝ) * θ),
      Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) (((k + 1 : ℕ) : ℝ) * θ)]
  have hci (a : ℝ) : IntervalIntegrable (fun x : ℝ => Real.cos (a * x)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [hsin_prod, intervalIntegral.integral_div, intervalIntegral.integral_sub (hci _) (hci _),
    hcos_int ((m : ℤ) - (k : ℤ)), hcos_int ((m : ℤ) + (k : ℤ) + 2)]
  have hne2 : ((m : ℤ) + (k : ℤ) + 2) ≠ 0 := by omega
  rw [if_neg hne2, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hmk : m = k
  · subst hmk
    simp only [sub_self, ↓reduceIte]
    norm_cast
    field_simp [hpi]
  · have hsub : ((m : ℤ) - (k : ℤ)) ≠ 0 := by omega
    simp [hmk, hsub]

private noncomputable def invVecFun (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, -x 1, -x 2, -x 3]

private lemma su2OfVec_invVecFun (x : EuclideanSpace ℝ (Fin 4)) :
    su2OfVec (invVecFun x) = (su2OfVec x)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [su2OfVec, invVecFun, Matrix.conjTranspose_apply])

private noncomputable def invIsometry :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := invVecFun
  invFun := invVecFun
  left_inv x := by ext i; fin_cases i <;> simp [invVecFun]
  right_inv x := by ext i; fin_cases i <;> simp [invVecFun]
  map_add' x y := by ext i; fin_cases i <;> simp [invVecFun] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [invVecFun]
  norm_map' x := by
    have hsq : ‖invVecFun x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [invVecFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    change ‖invVecFun x‖ = ‖x‖
    nlinarith [norm_nonneg (invVecFun x), norm_nonneg x]

private lemma projSU2_invIsometry {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    projSU2 (invIsometry x) = (projSU2 x)⁻¹ := by
  have hgx : invIsometry x ≠ 0 := fun h0 => hx (invIsometry.injective (by simpa using h0))
  apply Subtype.ext
  have hinv_eq : (((projSU2 x)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((projSU2 x : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := rfl
  rw [hinv_eq]
  simp only [projSU2, dif_neg hx, dif_neg hgx]
  rw [invIsometry.norm_map, ← invIsometry.map_smul]
  exact su2OfVec_invVecFun (‖x‖⁻¹ • x)

private lemma mu0_isInvInvariant : Measure.IsInvInvariant mu0 := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  refine ⟨?_⟩
  have hinv_meas : Measurable (Inv.inv : SU2 → SU2) := continuous_inv.measurable
  have h1 : mu0.map Inv.inv = muBall.map (Inv.inv ∘ projSU2) :=
    Measure.map_map hinv_meas projSU2_measurable
  have hzero : muBall ({(0 : EuclideanSpace ℝ (Fin 4))} : Set _) = 0 := by
    simp [muBall, Measure.restrict_apply, measure_singleton]
  have hae : (Inv.inv ∘ projSU2) =ᵐ[muBall] (projSU2 ∘ invIsometry) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hzero
    simp only [Set.mem_ofPred_eq, Function.comp_apply] at hx
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact hx (projSU2_invIsometry hne).symm
  have h2 : muBall.map (Inv.inv ∘ projSU2) = muBall.map (projSU2 ∘ invIsometry) :=
    Measure.map_congr hae
  have h3 : muBall.map (projSU2 ∘ invIsometry) = (muBall.map invIsometry).map projSU2 :=
    (Measure.map_map projSU2_measurable invIsometry.continuous.measurable).symm
  have hball_inv : muBall.map invIsometry = muBall := by
    have hmp : MeasurePreserving invIsometry volume volume := invIsometry.measurePreserving
    ext s hs
    rw [Measure.map_apply invIsometry.continuous.measurable hs]
    simp only [muBall, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs, Measure.restrict_apply (invIsometry.continuous.measurable hs)]
    congr 1
    have hpre : invIsometry ⁻¹' (s ∩ Metric.closedBall 0 1) =
        invIsometry ⁻¹' s ∩ Metric.closedBall 0 1 := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [← hpre, hmp.measure_preimage (hs.inter measurableSet_closedBall).nullMeasurableSet]
  change mu0.map Inv.inv = mu0
  rw [h1, h2, h3, hball_inv]
  rfl

private lemma haar_integral_inv (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (f : SU2 → ℂ) :
    ∫ g, f g⁻¹ ∂μ = ∫ g, f g ∂μ := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  have : MeasurableInv SU2 := ⟨continuous_inv.measurable⟩
  rw [haar_eq_mu0 μ]
  have : Measure.IsInvInvariant mu0 := mu0_isInvInvariant
  exact MeasureTheory.integral_inv_eq_self f mu0

private lemma haar_integral_mul_right (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (f : SU2 → ℂ) (h : SU2) :
    ∫ g, f (g * h) ∂μ = ∫ g, f g ∂μ := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  calc ∫ g, f (g * h) ∂μ
      = ∫ g, f (g⁻¹ * h) ∂μ := (haar_integral_inv μ (fun g => f (g * h))).symm
    _ = ∫ g, f ((h⁻¹ * g)⁻¹) ∂μ := by congr 1; ext g; simp [mul_inv_rev]
    _ = ∫ g, f g⁻¹ ∂μ := MeasureTheory.integral_mul_left_eq_self (fun g => f g⁻¹) h⁻¹
    _ = ∫ g, f g ∂μ := haar_integral_inv μ f

private lemma haar_integrable_of_continuous (μ : Measure SU2) [IsProbabilityMeasure μ]
    {f : SU2 → ℂ} (hf : Continuous f) : Integrable f μ := by
  have : CompactSpace SU2 := su2_compactSpace
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private noncomputable def matInt {m k : ℕ} (μ : Measure SU2)
    (M : SU2 → Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin m) (Fin k) ℂ :=
  Matrix.of fun i j => ∫ g, M g i j ∂μ

private lemma continuous_matrix_mul {a b c : ℕ}
    {f : SU2 → Matrix (Fin a) (Fin b) ℂ} {g : SU2 → Matrix (Fin b) (Fin c) ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) := by
  apply continuous_matrix; intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hg))

private lemma matInt_mul_left {m k r : ℕ} (μ : Measure SU2) [IsProbabilityMeasure μ]
    (A : Matrix (Fin m) (Fin k) ℂ) (M : SU2 → Matrix (Fin k) (Fin r) ℂ)
    (hM : Continuous M) :
    A * matInt μ M = matInt μ (fun g => A * M g) := by
  ext i j
  simp only [Matrix.mul_apply, matInt, Matrix.of_apply]
  have hint (s : Fin k) : Integrable (fun g => A i s * M g s j) μ :=
    haar_integrable_of_continuous μ (continuous_const.mul
      ((continuous_apply j).comp ((continuous_apply s).comp hM)))
  rw [integral_finsetSum _ (fun s _ => hint s)]
  refine Finset.sum_congr rfl fun s _ => (integral_const_mul _ _).symm

private lemma matInt_mul_right {m k r : ℕ} (μ : Measure SU2) [IsProbabilityMeasure μ]
    (M : SU2 → Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin r) ℂ)
    (hM : Continuous M) :
    matInt μ M * B = matInt μ (fun g => M g * B) := by
  ext i j
  simp only [Matrix.mul_apply, matInt, Matrix.of_apply]
  have hint (s : Fin k) : Integrable (fun g => M g i s * B s j) μ :=
    haar_integrable_of_continuous μ (((continuous_apply s).comp ((continuous_apply i).comp hM)).mul
      continuous_const)
  rw [integral_finsetSum _ (fun s _ => hint s)]
  refine Finset.sum_congr rfl fun s _ => (integral_mul_const _ _).symm

private lemma matInt_trace {m : ℕ} (μ : Measure SU2) [IsProbabilityMeasure μ]
    (M : SU2 → Matrix (Fin m) (Fin m) ℂ) (hM : Continuous M) :
    Matrix.trace (matInt μ M) = ∫ g, Matrix.trace (M g) ∂μ := by
  simp only [Matrix.trace, Matrix.diag, matInt, Matrix.of_apply]
  have hint (i : Fin m) : Integrable (fun g => M g i i) μ :=
    haar_integrable_of_continuous μ ((continuous_apply i).comp ((continuous_apply i).comp hM))
  rw [integral_finsetSum _ fun i _ => hint i]

private lemma schur_endomorphism {n : ℕ}
    (D : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ) (hirr : IsIrreducibleRep D)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hcomm : ∀ g : SU2, (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * T =
      T * (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    T = (Matrix.trace T / ((n + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hdeg : T.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast Nat.succ_ne_zero n
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root T.charpoly hdeg
  have hdet0 : (c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - T).det = 0 := by
    have h1 := Matrix.eval_charpoly T c
    rw [Polynomial.IsRoot.def.mp hc] at h1
    simpa [Matrix.smul_one_eq_diagonal] using h1.symm
  obtain ⟨v, hv0, hveq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let W : Submodule ℂ (Fin (n + 1) → ℂ) := LinearMap.ker (Matrix.mulVecLin (c • 1 - T))
  have hW_inv : ∀ g : SU2, ∀ w ∈ W,
      (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w ∈ W := by
    intro g w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    calc (c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - T) *ᵥ
          ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w)
        = ((c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - T) *
            (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *ᵥ w := by
          rw [Matrix.mulVec_mulVec]
      _ = ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
            (c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - T)) *ᵥ w := by
          congr 1
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hcomm g]
      _ = (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ
            ((c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - T) *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hvW : v ∈ W := LinearMap.mem_ker.mpr hveq
    rw [hbot, Submodule.mem_bot] at hvW
    exact hv0 hvW
  have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne_bot
  have hTc : T = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    have hzero : c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - T = 0 := by
      ext i j
      have hj : Pi.single j (1 : ℂ) ∈ W := hW_top ▸ trivial
      have h1 := congrFun (LinearMap.mem_ker.mp hj) i
      simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.one_apply, eq_comm] using h1
    exact (sub_eq_zero.mp hzero).symm
  have htr : Matrix.trace T = ((n + 1 : ℕ) : ℂ) * c := by
    rw [hTc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [htr, mul_div_cancel_left₀ c hne]
  exact hTc

private lemma schur_unitary_equiv {n : ℕ}
    (D₁ D₂ : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hirr₁ : IsIrreducibleRep D₁)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hT0 : T ≠ 0)
    (hinter : ∀ g : SU2, (D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * T =
      T * (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g : SU2, (D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
        U * (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * Uᴴ := by
  have hD_unit (D : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ) (g : SU2) :
      (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ * (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 ∧
      (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ = 1 := by
    refine ⟨?_, ?_⟩
    · have := Matrix.mem_unitaryGroup_iff'.mp (D g).2; rwa [Matrix.star_eq_conjTranspose] at this
    · have := Matrix.mem_unitaryGroup_iff.mp (D g).2; rwa [Matrix.star_eq_conjTranspose] at this
  have hD_inv (D : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ) (g : SU2) :
      ((D g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) =
        (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ := by
    have h1 : (D g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
      have := congrArg (fun x : Matrix.unitaryGroup (Fin (n + 1)) ℂ =>
        (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (by rw [← map_mul, inv_mul_cancel, map_one] : D g⁻¹ * D g = 1)
      simpa using this
    calc (D g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        = (D g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
            ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
              (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ) := by
          rw [(hD_unit D g).2, Matrix.mul_one]
      _ = ((D g⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
            (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) *
            (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ := by
          rw [Matrix.mul_assoc]
      _ = (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ := by rw [h1, Matrix.one_mul]

  have hTT_comm : ∀ g : SU2, (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (Tᴴ * T) =
      (Tᴴ * T) * (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    intro g
    have hconj := congrArg Matrix.conjTranspose (hinter g⁻¹)
    simp only [Matrix.conjTranspose_mul, hD_inv, Matrix.conjTranspose_conjTranspose] at hconj
    calc (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (Tᴴ * T)
        = ((D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * Tᴴ) * T := by rw [Matrix.mul_assoc]
      _ = (Tᴴ * (D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * T := by rw [← hconj]
      _ = Tᴴ * ((D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * T) := by rw [Matrix.mul_assoc]
      _ = Tᴴ * (T * (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by rw [hinter g]
      _ = (Tᴴ * T) * (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by rw [← Matrix.mul_assoc]
  have hTT_eq := schur_endomorphism D₁ hirr₁ (Tᴴ * T) hTT_comm
  have htr_eq : Matrix.trace (Tᴴ * T) = ((∑ i, ∑ j, ‖T j i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hsum_pos : 0 < ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖T j i‖ ^ 2 := by
    have hex : ∃ j i, T j i ≠ 0 := by
      by_contra h
      push Not at h
      exact hT0 (Matrix.ext fun j i => h j i)
    obtain ⟨j₀, i₀, hji⟩ := hex
    have hpos0 : 0 < ‖T j₀ i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hji)
    have hle1 : ‖T j₀ i₀‖ ^ 2 ≤ ∑ j : Fin (n + 1), ‖T j i₀‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin (n + 1) => ‖T j i₀‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
    have hle2 : (∑ j : Fin (n + 1), ‖T j i₀‖ ^ 2) ≤
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖T j i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin (n + 1) => ∑ j : Fin (n + 1), ‖T j i‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith
  let r : ℝ := (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖T j i‖ ^ 2) / ((n + 1 : ℕ) : ℝ)
  have hr_pos : 0 < r := div_pos hsum_pos (by positivity)
  have hTT_r : Tᴴ * T = (r : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    rw [hTT_eq, htr_eq]; congr 1; simp [r]
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ((Real.sqrt r)⁻¹ : ℂ) • T
  have hUU1 : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hTT_r, smul_smul]
    have hc : star ((Real.sqrt r)⁻¹ : ℂ) * ((Real.sqrt r)⁻¹ : ℂ) * (r : ℂ) = 1 := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
    rw [hc, one_smul]
  have hUU2 : U * Uᴴ = 1 := by
    have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr fun h0 => by
      have := congrArg Matrix.det hUU1
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact one_ne_zero this.symm)
    obtain ⟨uU, huU⟩ := hU_unit
    let uUi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ↑(uU⁻¹)
    have hmul1 : (uU : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * uUi = 1 := by exact_mod_cast uU.mul_inv
    have hinv_eq : Uᴴ = uUi := by
      calc Uᴴ = Uᴴ * ((uU : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * uUi) := by rw [hmul1, Matrix.mul_one]
        _ = (Uᴴ * U) * uUi := by rw [← Matrix.mul_assoc, huU]
        _ = uUi := by rw [hUU1, Matrix.one_mul]
    rw [hinv_eq, ← huU]; exact hmul1
  refine ⟨U, hUU1, hUU2, fun g => ?_⟩
  have hU_int : (D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * U =
      U * (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    dsimp only [U]
    rw [Matrix.mul_smul, Matrix.smul_mul, hinter g]
  calc (D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      = (D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (U * Uᴴ) := by rw [hUU2, Matrix.mul_one]
    _ = ((D₂ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * U) * Uᴴ := by rw [Matrix.mul_assoc]
    _ = (U * (D₁ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) * Uᴴ := by rw [hU_int]

private lemma matInt_intertwiner {m k : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ]
    (D₁ : SU2 →* Matrix.unitaryGroup (Fin k) ℂ) (hD₁ : Continuous fun g => (D₁ g : Matrix (Fin k) (Fin k) ℂ))
    (D₂ : SU2 →* Matrix.unitaryGroup (Fin m) ℂ) (hD₂ : Continuous fun g => (D₂ g : Matrix (Fin m) (Fin m) ℂ))
    (A : Matrix (Fin m) (Fin k) ℂ) (h : SU2) :
    let T := matInt μ (fun g => (D₂ g : Matrix (Fin m) (Fin m) ℂ) * A *
      (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ)
    (D₂ h : Matrix (Fin m) (Fin m) ℂ) * T = T * (D₁ h : Matrix (Fin k) (Fin k) ℂ) := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  intro T
  have hD₁H : Continuous fun g : SU2 => (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ := by
    apply continuous_matrix; intro i j
    exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hD₁))
  have hM_cont : Continuous fun g : SU2 =>
      (D₂ g : Matrix (Fin m) (Fin m) ℂ) * A * (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ :=
    continuous_matrix_mul (continuous_matrix_mul hD₂ continuous_const) hD₁H
  rw [matInt_mul_left μ _ _ hM_cont, matInt_mul_right μ _ _ hM_cont]
  ext i j
  simp only [matInt, Matrix.of_apply]
  rw [← MeasureTheory.integral_mul_left_eq_self (fun g =>
    ((D₂ g : Matrix (Fin m) (Fin m) ℂ) * A * (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ *
      (D₁ h : Matrix (Fin k) (Fin k) ℂ)) i j) h]
  congr 1; ext g
  have h1 : (D₂ (h * g) : Matrix (Fin m) (Fin m) ℂ) =
      (D₂ h : Matrix (Fin m) (Fin m) ℂ) * (D₂ g : Matrix (Fin m) (Fin m) ℂ) := by
    rw [map_mul]; rfl
  have h2 : (D₁ (h * g) : Matrix (Fin k) (Fin k) ℂ)ᴴ * (D₁ h : Matrix (Fin k) (Fin k) ℂ) =
      (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ := by
    have hmul : (D₁ (h * g) : Matrix (Fin k) (Fin k) ℂ) =
        (D₁ h : Matrix (Fin k) (Fin k) ℂ) * (D₁ g : Matrix (Fin k) (Fin k) ℂ) := by
      rw [map_mul]; rfl
    have hu : (D₁ h : Matrix (Fin k) (Fin k) ℂ)ᴴ * (D₁ h : Matrix (Fin k) (Fin k) ℂ) = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp (D₁ h).2; rwa [Matrix.star_eq_conjTranspose] at this
    rw [hmul, Matrix.conjTranspose_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hmat :
      (D₂ h : Matrix (Fin m) (Fin m) ℂ) *
        ((D₂ g : Matrix (Fin m) (Fin m) ℂ) * A * (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ) =
      (D₂ (h * g) : Matrix (Fin m) (Fin m) ℂ) * A * (D₁ (h * g) : Matrix (Fin k) (Fin k) ℂ)ᴴ *
        (D₁ h : Matrix (Fin k) (Fin k) ℂ) := by
    calc (D₂ h : Matrix (Fin m) (Fin m) ℂ) *
          ((D₂ g : Matrix (Fin m) (Fin m) ℂ) * A * (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ)
        = ((D₂ h : Matrix (Fin m) (Fin m) ℂ) * (D₂ g : Matrix (Fin m) (Fin m) ℂ)) * A *
            (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (D₂ (h * g) : Matrix (Fin m) (Fin m) ℂ) * A *
            ((D₁ (h * g) : Matrix (Fin k) (Fin k) ℂ)ᴴ * (D₁ h : Matrix (Fin k) (Fin k) ℂ)) := by
          rw [h1, h2]
      _ = (D₂ (h * g) : Matrix (Fin m) (Fin m) ℂ) * A * (D₁ (h * g) : Matrix (Fin k) (Fin k) ℂ)ᴴ *
            (D₁ h : Matrix (Fin k) (Fin k) ℂ) := by
          simp only [Matrix.mul_assoc]
  exact congrFun (congrFun hmat i) j

private lemma schur_avg_eq_scalar {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ]
    (D : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hD : Continuous fun g => (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (hirr : IsIrreducibleRep D) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matInt μ (fun g => (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A *
      (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ) =
      (Matrix.trace A / ((n + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  have hDH : Continuous fun g : SU2 => (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ := by
    apply continuous_matrix; intro i j
    exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hD))
  have hM_cont : Continuous fun g : SU2 =>
      (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A * (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ :=
    continuous_matrix_mul (continuous_matrix_mul hD continuous_const) hDH
  have hT := schur_endomorphism D hirr _ (matInt_intertwiner μ D hD D hD A)
  rw [matInt_trace μ _ hM_cont] at hT
  have htr : (∫ g, Matrix.trace ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A *
      (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ) ∂μ) = Matrix.trace A := by
    have hpt : ∀ g : SU2, Matrix.trace ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * A *
        (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ) = Matrix.trace A := fun g => by
      have hu : (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ *
          (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
        have := Matrix.mem_unitaryGroup_iff'.mp (D g).2; rwa [Matrix.star_eq_conjTranspose] at this
      rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  rwa [htr] at hT

private lemma mul_single_mul_conjTranspose {m k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin k) (Fin k) ℂ)
    (i r : Fin m) (j s : Fin k) :
    (A * Matrix.single r s (1 : ℂ) * Bᴴ) i j = A i r * star (B j s) := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single s]
  · congr 1
    rw [Finset.sum_eq_single r]
    · simp
    · intro a _ har; simp [har.symm]
    · intro h0; exact (h0 (Finset.mem_univ r)).elim
  · intro b _ hbs
    have hzero : (∑ a : Fin m, A i a * if r = a ∧ s = b then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hbs.symm]
    rw [hzero, zero_mul]
  · intro h0; exact (h0 (Finset.mem_univ s)).elim

private lemma schur_matrix_entries_same {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ]
    (D : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hD : Continuous fun g => (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (hirr : IsIrreducibleRep D) (i j k l : Fin (n + 1)) :
    (∫ g, (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j *
      star ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k l) ∂μ) =
      if i = k ∧ j = l then 1 / ((n + 1 : ℕ) : ℂ) else 0 := by
  have h := congrFun (congrFun (schur_avg_eq_scalar μ D hD hirr (Matrix.single j l (1 : ℂ))) i) k
  simp only [matInt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
  have hent : ∀ g : SU2,
      ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * Matrix.single j l (1 : ℂ) *
        (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ) i k =
        (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j *
          star ((D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k l) := fun g =>
    mul_single_mul_conjTranspose _ _ i j k l
  simp_rw [hent] at h
  have htr : Matrix.trace (Matrix.single j l (1 : ℂ)) = if j = l then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl, Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [haj.symm]
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    · rw [if_neg hjl]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : ¬ (j = a ∧ l = a) := fun ⟨h1, h2⟩ => hjl (h1.trans h2.symm)
      simp [this]
  rw [h, htr]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

private lemma schur_intertwiner_zero_of_ne_dim {m k : ℕ} (hne : m ≠ k)
    (D₁ : SU2 →* Matrix.unitaryGroup (Fin k) ℂ) (hirr₁ : IsIrreducibleRep D₁)
    (D₂ : SU2 →* Matrix.unitaryGroup (Fin m) ℂ) (hirr₂ : IsIrreducibleRep D₂)
    (T : Matrix (Fin m) (Fin k) ℂ)
    (hinter : ∀ g : SU2, (D₂ g : Matrix (Fin m) (Fin m) ℂ) * T =
      T * (D₁ g : Matrix (Fin k) (Fin k) ℂ)) :
    T = 0 := by
  by_contra hT0
  let K : Submodule ℂ (Fin k → ℂ) := LinearMap.ker (Matrix.mulVecLin T)
  have hK_inv : ∀ g : SU2, ∀ w ∈ K, (D₁ g : Matrix (Fin k) (Fin k) ℂ) *ᵥ w ∈ K := fun g w hw => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, ← hinter g, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hT0; ext i j
    have hj : Pi.single j (1 : ℂ) ∈ K := htop ▸ trivial
    simpa [Matrix.mulVec_single_one] using congrFun (LinearMap.mem_ker.mp hj) i
  have hK_bot : K = ⊥ := (hirr₁ K hK_inv).resolve_right hK_ne_top
  let R : Submodule ℂ (Fin m → ℂ) := LinearMap.range (Matrix.mulVecLin T)
  have hR_inv : ∀ g : SU2, ∀ w ∈ R, (D₂ g : Matrix (Fin m) (Fin m) ℂ) *ᵥ w ∈ R := fun g w hw => by
    rcases LinearMap.mem_range.mp hw with ⟨u, rfl⟩
    refine LinearMap.mem_range.mpr ⟨(D₁ g : Matrix (Fin k) (Fin k) ℂ) *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinter g]
  have hR_ne_bot : R ≠ ⊥ := by
    intro hbot
    apply hT0; ext i j
    have hj : T *ᵥ Pi.single j (1 : ℂ) ∈ R := LinearMap.mem_range.mpr ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hj
    simpa [Matrix.mulVec_single_one] using congrFun hj i
  have hR_top : R = ⊤ := (hirr₂ R hR_inv).resolve_left hR_ne_bot
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin T)
  change Module.finrank ℂ R + Module.finrank ℂ K = Module.finrank ℂ (Fin k → ℂ) at hrn
  rw [hR_top, hK_bot, finrank_top, finrank_bot, add_zero, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hrn
  exact hne hrn

private lemma schur_matrix_entries_ne_dim {m k : ℕ} (hne : m ≠ k)
    (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (D₁ : SU2 →* Matrix.unitaryGroup (Fin k) ℂ)
    (hD₁ : Continuous fun g => (D₁ g : Matrix (Fin k) (Fin k) ℂ)) (hirr₁ : IsIrreducibleRep D₁)
    (D₂ : SU2 →* Matrix.unitaryGroup (Fin m) ℂ)
    (hD₂ : Continuous fun g => (D₂ g : Matrix (Fin m) (Fin m) ℂ)) (hirr₂ : IsIrreducibleRep D₂)
    (i : Fin m) (j : Fin k) (r : Fin m) (s : Fin k) :
    (∫ g, (D₂ g : Matrix (Fin m) (Fin m) ℂ) i r *
      star ((D₁ g : Matrix (Fin k) (Fin k) ℂ) j s) ∂μ) = 0 := by
  have hT0 := schur_intertwiner_zero_of_ne_dim hne D₁ hirr₁ D₂ hirr₂ _
    (matInt_intertwiner μ D₁ hD₁ D₂ hD₂ (Matrix.single r s (1 : ℂ)))
  have h := congrFun (congrFun hT0 i) j
  simp only [matInt, Matrix.of_apply, Matrix.zero_apply] at h
  have hent : ∀ g : SU2,
      ((D₂ g : Matrix (Fin m) (Fin m) ℂ) * Matrix.single r s (1 : ℂ) *
        (D₁ g : Matrix (Fin k) (Fin k) ℂ)ᴴ) i j =
        (D₂ g : Matrix (Fin m) (Fin m) ℂ) i r *
          star ((D₁ g : Matrix (Fin k) (Fin k) ℂ) j s) := fun g =>
    mul_single_mul_conjTranspose _ _ i r j s
  simpa only [hent] using h

private lemma chi_convolution (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (m r : ℕ) (g : SU2) :
    (∫ h, chi m (g * h⁻¹) * chi r h ∂μ) =
      if m = r then chi m g / ((m + 1 : ℕ) : ℂ) else 0 := by
  have hcoe (a b : SU2) : ((a * b : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (a : Matrix (Fin 2) (Fin 2) ℂ) * (b : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hinv_std (k : ℕ) (h : SU2) :
      stdMat k ((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        (stdMat k (h : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
    rw [stdMat_conjTranspose]; rfl
  have hexpand : ∀ h : SU2, chi m (g * h⁻¹) * chi r h =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (r + 1),
        stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) a b *
          (stdMat r (h : Matrix (Fin 2) (Fin 2) ℂ) c c *
            star (stdMat m (h : Matrix (Fin 2) (Fin 2) ℂ) a b)) := fun h => by
    unfold chi
    rw [hcoe, stdMat_mul, hinv_std]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  simp_rw [hexpand]
  have hint (a b : Fin (m + 1)) (c : Fin (r + 1)) :
      Integrable (fun h : SU2 =>
        stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) a b *
          (stdMat r (h : Matrix (Fin 2) (Fin 2) ℂ) c c *
            star (stdMat m (h : Matrix (Fin 2) (Fin 2) ℂ) a b))) μ :=
    haar_integrable_of_continuous μ (continuous_const.mul
      (((continuous_apply c).comp ((continuous_apply c).comp (stdMat_continuous r))).mul
        (continuous_star.comp ((continuous_apply b).comp ((continuous_apply a).comp (stdMat_continuous m))))))
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hint a b c]
  simp_rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint _ b c]
  simp_rw [integral_finsetSum _ fun c _ => hint _ _ c]
  simp_rw [integral_const_mul]
  by_cases hmr : m = r
  · subst hmr
    rw [if_pos rfl]
    have hent (a b c : Fin (m + 1)) :
        (∫ h, stdMat m (h : Matrix (Fin 2) (Fin 2) ℂ) c c *
          star (stdMat m (h : Matrix (Fin 2) (Fin 2) ℂ) a b) ∂μ) =
          if c = a ∧ c = b then 1 / ((m + 1 : ℕ) : ℂ) else 0 :=
      schur_matrix_entries_same μ (stdRep m) (stdMat_continuous m) (stdRep_isIrreducible m) c c a b
    simp_rw [hent]
    unfold chi Matrix.trace Matrix.diag
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [div_eq_mul_inv]
      · intro c _ hca; simp [hca]
      · intro h0; exact (h0 (Finset.mem_univ a)).elim
    · intro b _ hba
      refine Finset.sum_eq_zero fun c _ => ?_
      have : ¬ (c = a ∧ c = b) := fun ⟨h1, h2⟩ => hba (h2.symm.trans h1)
      simp [this]
    · intro h0; exact (h0 (Finset.mem_univ a)).elim
  · rw [if_neg hmr]
    have hne : r + 1 ≠ m + 1 := by omega
    have hent (a b : Fin (m + 1)) (c : Fin (r + 1)) :
        (∫ h, stdMat r (h : Matrix (Fin 2) (Fin 2) ℂ) c c *
          star (stdMat m (h : Matrix (Fin 2) (Fin 2) ℂ) a b) ∂μ) = 0 :=
      schur_matrix_entries_ne_dim hne μ (stdRep m) (stdMat_continuous m) (stdRep_isIrreducible m)
        (stdRep r) (stdMat_continuous r) (stdRep_isIrreducible r) c a c b
    simp_rw [hent]; simp

private lemma irrep_unitarily_equiv_stdRep {n : ℕ}
    (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (D : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hD : Continuous fun g => (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
    (hirr : IsIrreducibleRep D) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g : SU2, (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
        U * stdMat n (g : Matrix (Fin 2) (Fin 2) ℂ) * Uᴴ := by

  have hex_m : ∃ m : ℕ, (∫ g, Matrix.trace (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
      star (chi m g) ∂μ) ≠ 0 := by
    by_contra hall
    push Not at hall
    let φ : ℝ → ℂ := fun θ =>
      Matrix.trace (D (diagTorus θ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (Real.sin θ : ℂ)
    have hdiag_cont : Continuous diagTorus := by
      apply Continuous.subtype_mk
      apply continuous_matrix; intro i j
      fin_cases i <;> fin_cases j <;> simp
      · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)
      · exact continuous_const
      · exact continuous_const
      · exact Complex.continuous_exp.comp (((Complex.continuous_ofReal).mul continuous_const).neg)
    have htr_cont : Continuous (fun g : SU2 => Matrix.trace (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hD)
    have hφ_cont : Continuous φ :=
      (htr_cont.comp hdiag_cont).mul (Complex.continuous_ofReal.comp Real.continuous_sin)
    have htr_conj : ∀ h g : SU2,
        Matrix.trace (D (h⁻¹ * g * h) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
          Matrix.trace (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      intro h g
      have h1 : (D (h⁻¹ * g * h) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
          (D h⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
            (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
            (D h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
        rw [map_mul, map_mul]; rfl
      have h2 : (D h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
          (D h⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
        have := congrArg (fun x : Matrix.unitaryGroup (Fin (n + 1)) ℂ =>
          (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (by rw [← map_mul, mul_inv_cancel, map_one] : D h * D h⁻¹ = 1)
        simpa using this
      rw [h1, Matrix.trace_mul_cycle, h2, Matrix.one_mul]

    have hweyl_diag : ∀ θ : ℝ, weylJ⁻¹ * diagTorus (-θ) * weylJ = diagTorus θ := by
      intro θ
      apply Subtype.ext
      have hcoe (a b : SU2) : ((a * b : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          (a : Matrix (Fin 2) (Fin 2) ℂ) * (b : Matrix (Fin 2) (Fin 2) ℂ) := rfl
      have hwinv : ((weylJ⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          (weylJ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := rfl
      rw [hcoe, hcoe, hwinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [weylJ, diagTorus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    have hφ_odd : ∀ θ : ℝ, φ (-θ) = -φ θ := fun θ => by
      dsimp only [φ]
      rw [← htr_conj weylJ (diagTorus (-θ)), hweyl_diag θ, Real.sin_neg, Complex.ofReal_neg, mul_neg]

    have hsin_zero : ∀ m : ℕ,
        (∫ θ in (0 : ℝ)..Real.pi, φ θ * (Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ)) = 0 := by
      intro m
      have h0 := hall m
      have hconj : ∀ h g : SU2,
          Matrix.trace (D (h⁻¹ * g * h) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
              star (chi m (h⁻¹ * g * h)) =
            Matrix.trace (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * star (chi m g) := fun h g => by
        rw [htr_conj h g, chi_conj m h g]
      have hprod_cont : Continuous (fun g : SU2 =>
          Matrix.trace (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * star (chi m g)) :=
        htr_cont.mul (continuous_star.comp (chi_continuous m))
      rw [weyl_class_integral μ _ hprod_cont hconj] at h0
      have h2pi : ((2 / Real.pi : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
      have hint0 := (mul_eq_zero.mp h0).resolve_left h2pi
      rw [← hint0]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [φ]
      rw [chi_star, Complex.ofReal_pow, sq]
      calc Matrix.trace (D (diagTorus θ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (Real.sin θ : ℂ) *
            (Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ)
          = Matrix.trace (D (diagTorus θ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * (Real.sin θ : ℂ) *
              (chi m (diagTorus θ) * (Real.sin θ : ℂ)) := by rw [chi_diagTorus_mul_sin]
        _ = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) *
              (Matrix.trace (D (diagTorus θ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
                chi m (diagTorus θ)) := by ring

    haveI h2pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have hφ_end : φ (-Real.pi) = φ (-Real.pi + 2 * Real.pi) := by
      have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [h1]; simp [φ]
    let F_circ : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi) φ,
        AddCircle.liftIoc_continuous hφ_end hφ_cont.continuousOn⟩

    have hfc_zero : ∀ k : ℤ, fourierCoeff F_circ k = 0 := by
      intro k
      change fourierCoeff (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) φ) k = 0
      rw [fourierCoeff_eq_intervalIntegral _ k (-Real.pi)]
      have hadd : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [hadd]
      suffices hzero : (∫ x in (-Real.pi)..Real.pi,
          @fourier (2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) •
            AddCircle.liftIoc (2 * Real.pi) (-Real.pi) φ (x : AddCircle (2 * Real.pi))) = 0 by
        rw [hzero, smul_zero]

      have heq_int : (∫ x in (-Real.pi)..Real.pi,
          @fourier (2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) •
            AddCircle.liftIoc (2 * Real.pi) (-Real.pi) φ (x : AddCircle (2 * Real.pi))) =
          ∫ x in (-Real.pi)..Real.pi, Complex.exp (-((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x := by
        refine intervalIntegral.integral_congr_ae ?_
        have hsing : volume ({(-Real.pi : ℝ)} : Set ℝ) = 0 := measure_singleton _
        filter_upwards [compl_mem_ae_iff.mpr hsing] with x hxmem hxIoc
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hxIoc
        have hx' : x ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          rw [hadd]; exact hxIoc
        rw [AddCircle.liftIoc_coe_apply hx', fourier_coe_apply, smul_eq_mul]
        congr 2
        have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast
        field_simp [hpiC]
      rw [heq_int]

      have hc_int : Continuous (fun x : ℝ => Complex.exp (-((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul hφ_cont
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc_int.intervalIntegrable (-Real.pi) 0) (hc_int.intervalIntegrable 0 Real.pi)]
      have hneg_part : (∫ x in (-Real.pi)..0, Complex.exp (-((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x) =
          ∫ x in (0 : ℝ)..Real.pi, -(Complex.exp (((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x) := by
        have hsub := intervalIntegral.integral_comp_neg
          (fun x : ℝ => Complex.exp (-((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x) (a := (0 : ℝ)) (b := Real.pi)
        simp only [neg_zero] at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [hφ_odd x]; push_cast; simp only [neg_mul, mul_neg, neg_neg]
      have hc_neg : Continuous (fun x : ℝ =>
          -(Complex.exp (((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x)) :=
        ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul hφ_cont).neg
      rw [hneg_part, ← intervalIntegral.integral_add
        (hc_neg.intervalIntegrable 0 Real.pi)
        (hc_int.intervalIntegrable 0 Real.pi)]
      have hcombine : ∀ x : ℝ,
          -(Complex.exp (((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x) +
            Complex.exp (-((k : ℝ) : ℂ) * (x : ℂ) * Complex.I) * φ x =
          (-2 * Complex.I) * (φ x * (Real.sin ((k : ℝ) * x) : ℂ)) := fun x => by
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : -(((k : ℝ) * x : ℝ) : ℂ) * Complex.I = -((k : ℝ) : ℂ) * (x : ℂ) * Complex.I := by
          push_cast; ring
        have h2 : (((k : ℝ) * x : ℝ) : ℂ) * Complex.I = ((k : ℝ) : ℂ) * (x : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, h2]
        linear_combination (Complex.exp (-↑↑k * ↑x * Complex.I) -
          Complex.exp (↑↑k * ↑x * Complex.I)) * φ x * Complex.I_sq
      simp_rw [hcombine, intervalIntegral.integral_const_mul]
      suffices hs : (∫ x in (0 : ℝ)..Real.pi, φ x * (Real.sin ((k : ℝ) * x) : ℂ)) = 0 by
        rw [hs, mul_zero]
      rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) :=
          ⟨k.natAbs - 1, by omega⟩
        rw [hm]
        have hrew : (fun x : ℝ => φ x * (Real.sin (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * x) : ℂ)) =
            fun x => -(φ x * (Real.sin (((m + 1 : ℕ) : ℝ) * x) : ℂ)) := by
          ext x
          simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, Complex.ofReal_neg,
            mul_neg]
        rw [hrew, intervalIntegral.integral_neg, hsin_zero m, neg_zero]
      · simp only [Int.cast_zero, zero_mul, Real.sin_zero, Complex.ofReal_zero, mul_zero,
          intervalIntegral.integral_zero]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) :=
          ⟨k.natAbs - 1, by omega⟩
        rw [hm]
        simp only [Int.cast_natCast]
        exact hsin_zero m

    have hF_zero : ∀ x : AddCircle (2 * Real.pi), F_circ x = 0 := by
      intro x
      have hsumm : Summable (fourierCoeff F_circ) := by
        have hfun0 : fourierCoeff F_circ = 0 := funext hfc_zero
        rw [hfun0]; exact summable_zero
      have hhs := has_pointwise_sum_fourier_series_of_summable hsumm x
      have h0 : HasSum (fun i : ℤ => fourierCoeff F_circ i • fourier i x) 0 := by
        simp_rw [hfc_zero, zero_smul]; exact hasSum_zero
      exact hhs.unique h0

    have htr_open : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        Matrix.trace (D (diagTorus θ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
      intro θ hθ
      have hmem : θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
      have h0 : φ θ = 0 := by
        have := hF_zero (θ : AddCircle (2 * Real.pi))
        dsimp only [F_circ, ContinuousMap.coe_mk] at this
        rwa [AddCircle.liftIoc_coe_apply hmem] at this
      have hsin_ne : (Real.sin θ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
      exact (mul_eq_zero.mp h0).resolve_right hsin_ne

    have hlim : Filter.Tendsto (fun θ : ℝ => Matrix.trace (D (diagTorus θ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Matrix.trace (D (diagTorus 0) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) :=
      (htr_cont.comp hdiag_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Filter.Tendsto (fun θ : ℝ => Matrix.trace (D (diagTorus θ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos), self_mem_nhdsWithin] with θ hpi h0
        exact (htr_open θ ⟨h0, hpi⟩).symm)
    have htr0 : Matrix.trace (D (diagTorus 0) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 :=
      tendsto_nhds_unique hlim hlim0
    have hdiag0 : diagTorus 0 = 1 := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagTorus]
    rw [hdiag0, map_one] at htr0
    have htr1 : Matrix.trace (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = ((n + 1 : ℕ) : ℂ) := by
      simp [Matrix.trace_one]
    change Matrix.trace (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 at htr0
    rw [htr1] at htr0
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) htr0
  obtain ⟨m, hm_ne⟩ := hex_m

  have hmn : m = n := by
    by_contra hne
    have hne' : n + 1 ≠ m + 1 := by omega
    apply hm_ne
    have hexpand : ∀ g : SU2, Matrix.trace (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * star (chi m g) =
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i i *
            star (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) j j) := fun g => by
      simp only [chi, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hexpand]
    have hint (i : Fin (n + 1)) (j : Fin (m + 1)) :
        Integrable (fun g : SU2 =>
          (D g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i i *
            star (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) j j)) μ :=
      haar_integrable_of_continuous μ
        (((continuous_apply i).comp ((continuous_apply i).comp hD)).mul
          (continuous_star.comp ((continuous_apply j).comp ((continuous_apply j).comp (stdMat_continuous m)))))
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact schur_matrix_entries_ne_dim hne' μ (stdRep m) (stdMat_continuous m)
      (stdRep_isIrreducible m) D hD hirr i j i j
  subst hmn

  have hex_ij : ∃ i j : Fin (m + 1),
      (∫ g, (D g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i i *
        star (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) j j) ∂μ) ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hm_ne
    have hexpand : ∀ g : SU2, Matrix.trace (D g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * star (chi m g) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (D g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i i *
            star (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) j j) := fun g => by
      simp only [chi, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp_rw [hexpand]
    have hint (i j : Fin (m + 1)) :
        Integrable (fun g : SU2 =>
          (D g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i i *
            star (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) j j)) μ :=
      haar_integrable_of_continuous μ
        (((continuous_apply i).comp ((continuous_apply i).comp hD)).mul
          (continuous_star.comp ((continuous_apply j).comp ((continuous_apply j).comp (stdMat_continuous m)))))
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact Finset.sum_eq_zero fun j _ => h0 i j
  obtain ⟨i₀, j₀, hij₀⟩ := hex_ij
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    matInt μ (fun g => (D g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * Matrix.single i₀ j₀ (1 : ℂ) *
      (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ))ᴴ)
  have hT_ne : T ≠ 0 := by
    intro hT0
    apply hij₀
    have h := congrFun (congrFun hT0 i₀) j₀
    simp only [T, matInt, Matrix.of_apply, Matrix.zero_apply] at h
    have hent : ∀ g : SU2,
        ((D g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * Matrix.single i₀ j₀ (1 : ℂ) *
          (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) i₀ j₀ =
          (D g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i₀ i₀ *
            star (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ) j₀ j₀) := fun g =>
      mul_single_mul_conjTranspose _ _ i₀ i₀ j₀ j₀
    simpa only [hent] using h
  exact schur_unitary_equiv (stdRep m) D (stdRep_isIrreducible m) T hT_ne
    (matInt_intertwiner μ (stdRep m) (stdMat_continuous m) D hD (Matrix.single i₀ j₀ 1))

private lemma chi_inv (m : ℕ) (g : SU2) : chi m g⁻¹ = chi m g := by
  have hinv : stdMat m ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (stdMat m (g : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
    rw [stdMat_conjTranspose]; rfl
  simp only [chi, hinv, Matrix.trace_conjTranspose]
  exact chi_star m g

private lemma chi_one (m : ℕ) : chi m 1 = ((m + 1 : ℕ) : ℂ) := by
  have h1 : ((1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  simp [chi, h1, stdMat_one, Matrix.trace_one]

private noncomputable def kronD (n : ℕ) (g : SU2) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  stdMat n (g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ stdMat n (g : Matrix (Fin 2) (Fin 2) ℂ)

private lemma kronD_mul (n : ℕ) (g h : SU2) :
    kronD n (g * h) = kronD n g * kronD n h := by
  have hcoe : ((g * h : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  simp only [kronD, hcoe, stdMat_mul, Matrix.mul_kronecker_mul]

private lemma kronD_one (n : ℕ) : kronD n 1 = 1 := by
  have h1 : ((1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  simp only [kronD, h1, stdMat_one, Matrix.one_kronecker_one]

private lemma kronD_inv (n : ℕ) (g : SU2) : kronD n g⁻¹ = (kronD n g)ᴴ := by
  have hinv : ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := rfl
  simp only [kronD, hinv, ← stdMat_conjTranspose, Matrix.conjTranspose_kronecker]

private lemma kronD_conjTranspose_mul_self (n : ℕ) (g : SU2) :
    (kronD n g)ᴴ * kronD n g = 1 := by
  rw [← kronD_inv, ← kronD_mul, inv_mul_cancel, kronD_one]

private lemma kronD_mul_conjTranspose_self (n : ℕ) (g : SU2) :
    kronD n g * (kronD n g)ᴴ = 1 := by
  rw [← kronD_inv, ← kronD_mul, mul_inv_cancel, kronD_one]

private lemma kronD_trace (n : ℕ) (g : SU2) :
    Matrix.trace (kronD n g) = (chi n g) ^ 2 := by
  simp only [kronD, Matrix.trace_kronecker, chi, sq]

private lemma kronD_continuous (n : ℕ) : Continuous (kronD n) := by
  apply continuous_matrix; intro p q
  simp only [kronD, Matrix.kroneckerMap_apply]
  exact ((continuous_apply q.1).comp ((continuous_apply p.1).comp (stdMat_continuous n))).mul
    ((continuous_apply q.2).comp ((continuous_apply p.2).comp (stdMat_continuous n)))
private abbrev Vn (n : ℕ) := Fin (n+1)
private abbrev TT (n : ℕ) := (Vn n) × (Vn n)
private abbrev Mat (n : ℕ) := Matrix (Vn n) (Vn n) ℂ
private abbrev Big (n : ℕ) := Matrix (TT n) (TT n) ℂ
private noncomputable abbrev R (n : ℕ) (g : SU2) : Mat n :=
  stdMat n (g : Matrix (Fin 2) (Fin 2) ℂ)

private lemma R_inv (n : ℕ) (g : SU2) : R n g⁻¹ = (R n g)ᴴ := by
  unfold R
  rw [stdMat_conjTranspose]
  rfl

private lemma R_unit (n : ℕ) (g : SU2) : (R n g)ᴴ * R n g = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (stdRep n g).2

private lemma R_unit' (n : ℕ) (g : SU2) : R n g * (R n g)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (stdRep n g).2

private lemma R_mul (n : ℕ) (g h : SU2) : R n (g*h) = R n g * R n h :=
  stdMat_mul n _ _

private lemma Kentry (n : ℕ) (p q : TT n) :
    Continuous fun g => kronD n g p q :=
  (continuous_apply q).comp ((continuous_apply p).comp (kronD_continuous n))

private lemma Rentry (n : ℕ) (p q : Vn n) :
    Continuous fun g => R n g p q :=
  (continuous_apply q).comp ((continuous_apply p).comp (stdMat_continuous n))

private lemma cg_nonzero (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (n j : ℕ) (hj : j ≤ n) :
    ∃ T : Matrix (TT n) (Vn (2*j)) ℂ, T ≠ 0 ∧ ∀ g : SU2, kronD n g * T = T * R (2*j) g := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  have hint : (∫ g, (kronD n g).trace * star (chi (2*j) g) ∂μ) = 1 := by
    simp_rw [kronD_trace, chi_mul_self, sum_mul]
    have hc (k : ℕ) : Integrable (fun g => chi (2*k) g * star (chi (2*j) g)) μ :=
      haar_integrable_of_continuous μ ((chi_continuous (2*k)).mul (continuous_star.comp (chi_continuous (2*j))))
    rw [integral_finsetSum _ fun k _ => hc k]
    simp_rw [chi_orthonormal]
    simp [hj, Nat.lt_succ_iff]
  obtain ⟨u,v,huv⟩ : ∃ u : TT n, ∃ v : Vn (2*j),
      (∫ g, kronD n g u u * star (R (2*j) g v v) ∂μ) ≠ 0 := by
    by_contra! h
    have hz : (∫ g, (kronD n g).trace * star (chi (2*j) g) ∂μ) = 0 := by
      have he (g : SU2) : (kronD n g).trace * star (chi (2*j) g) =
          ∑ u : TT n, ∑ v : Vn (2*j), kronD n g u u * star (R (2*j) g v v) := by
        simp only [chi, R, Matrix.trace, Matrix.diag, star_sum, sum_mul, mul_sum]
        rw [sum_comm]
      simp_rw [he]
      have hi (u : TT n) (v : Vn (2*j)) : Integrable (fun g => kronD n g u u * star (R (2*j) g v v)) μ :=
        haar_integrable_of_continuous μ ((Kentry n u u).mul (continuous_star.comp (Rentry (2*j) v v)))
      rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hi u v]
      refine sum_eq_zero fun u _ => ?_
      rw [integral_finsetSum _ fun v _ => hi u v]
      exact sum_eq_zero fun v _ => h u v
    exact one_ne_zero (hint.symm.trans hz)
  let T : Matrix (TT n) (Vn (2*j)) ℂ := Matrix.of fun i k =>
    ∫ g, kronD n g i u * star (R (2*j) g k v) ∂μ
  refine ⟨T, fun h => huv (congrFun (congrFun h u) v), fun g => ?_⟩
  have eq : kronD n g * T * (R (2*j) g)ᴴ = T := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply]
    simp_rw [← integral_const_mul, sum_mul, ← integral_mul_const]
    have hi (a : TT n) (b : Vn (2*j)) : Integrable (fun h => kronD n g i a * (kronD n h a u * star (R (2*j) h b v)) * star (R (2*j) g k b)) μ := haar_integrable_of_continuous μ
      ((continuous_const (y := kronD n g i a) |>.mul ((Kentry n a u).mul
        (continuous_star.comp (Rentry (2*j) b v)))).mul (continuous_const (y := star (R (2*j) g k b))))
    have transfer (b : Vn (2*j)) := integral_finsetSum univ (fun a _ => hi a b)
    simp_rw [← transfer]
    rw [← integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => hi a b]
    rw [← integral_mul_left_eq_self (fun h => kronD n h i u * star (R (2*j) h k v)) g]
    apply integral_congr_ae
    filter_upwards with h
    simp only [kronD_mul, R_mul, Matrix.mul_apply, star_sum, star_mul', mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    ring
  rw [← Matrix.mul_one (kronD n g * T), ← R_unit (2*j) g, ← Matrix.mul_assoc, eq]

open scoped ComplexOrder

private structure SplitRep (n : ℕ) where
  v : ∀ j : ℕ, Matrix (TT n) (Vn (2*j)) ℂ
  iso : ∀ j ≤ n, (v j)ᴴ * v j = 1
  intertw : ∀ j (g : SU2), kronD n g * v j = v j * R (2*j) g

private lemma adj_int {n j : ℕ} (T : Matrix (TT n) (Vn (2*j)) ℂ)
    (ht : ∀ g, kronD n g * T = T * R (2*j) g) (g : SU2) :
    Tᴴ * kronD n g = R (2*j) g * Tᴴ := by
  simpa only [Matrix.conjTranspose_mul,kronD_inv,R_inv,Matrix.conjTranspose_conjTranspose]
    using congrArg Matrix.conjTranspose (ht g⁻¹)

private lemma tensor_decomposition (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (n : ℕ) : Nonempty (SplitRep n) := by
  have hv (j : ℕ) : ∃ V : Matrix (TT n) (Vn (2*j)) ℂ, (j ≤ n → Vᴴ * V = 1) ∧
      ∀ g, kronD n g * V = V * R (2*j) g := by
    by_cases hj : j ≤ n
    · obtain ⟨T,hn,ht⟩ := cg_nonzero μ n j hj
      have hcomm (g : SU2) : R (2*j) g * (Tᴴ * T) = Tᴴ * T * R (2*j) g := by
        rw [← Matrix.mul_assoc, ← adj_int T ht, Matrix.mul_assoc, ht, Matrix.mul_assoc]
      have hs := schur_endomorphism (stdRep (2*j)) (stdRep_isIrreducible _) (Tᴴ * T) hcomm
      let r : ℝ := (∑ i, ∑ k, ‖T k i‖ ^ 2) / ((2*j+1 : ℕ) : ℝ)
      have he : (Tᴴ * T).trace = ((∑ i, ∑ k, ‖T k i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
          Complex.ofReal_sum,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
      have hr : 0 < r := by
        have hn' : (∑ i, ∑ k, ‖T k i‖ ^ 2) ≠ 0 := fun h =>
          hn (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [he,h,Complex.ofReal_zero]))
        exact div_pos (lt_of_le_of_ne (by positivity) hn'.symm) (by positivity)
      have hTT : Tᴴ * T = (r : ℂ) • (1 : Mat (2*j)) := by
        rw [hs,he]
        simp [r]
      let c : ℂ := (Real.sqrt r : ℂ)⁻¹
      have hc : star c * c * (r : ℂ) = 1 := by
        rw [show star c = c by simp [c]]
        unfold c
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne']
      refine ⟨c • T, fun _ => ?_, fun g => ?_⟩
      · rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hTT,smul_smul,hc,one_smul]
      · rw [Matrix.mul_smul,Matrix.smul_mul,ht]
    · exact ⟨0, fun h => (hj h).elim, fun g => by simp⟩
  choose v hi ht using hv
  exact ⟨⟨v,hi,ht⟩⟩

private noncomputable def proj {n : ℕ} (s : SplitRep n) (j : ℕ) : Big n := s.v j * (s.v j)ᴴ

private noncomputable def dimJ (j : ℕ) : ℂ := 2*(j : ℂ)+1
private lemma dim_ne (j : ℕ) : dimJ j ≠ 0 := by
  unfold dimJ
  exact_mod_cast (by omega : 2*j+1 ≠ 0)

private lemma projH {n : ℕ} (s : SplitRep n) (j : ℕ) : (proj s j)ᴴ = proj s j := by
  simp [proj]

private lemma proj_comm {n : ℕ} (s : SplitRep n) (j : ℕ) (g : SU2) :
    kronD n g * proj s j = proj s j * kronD n g := by
  rw [proj, ← Matrix.mul_assoc, s.intertw, Matrix.mul_assoc, Matrix.mul_assoc,
    adj_int _ (s.intertw j)]

private lemma offblock {n : ℕ} (s : SplitRep n) (X : Big n)
    (hc : ∀ g, kronD n g * X = X * kronD n g) {j k : ℕ} (hne : j ≠ k) :
    (s.v j)ᴴ * X * s.v k = 0 := by
  refine schur_intertwiner_zero_of_ne_dim (by omega : 2*j+1 ≠ 2*k+1)
    (stdRep (2*k)) (stdRep_isIrreducible _) (stdRep (2*j)) (stdRep_isIrreducible _) _ ?_
  intro g
  change R (2*j) g * _ = _ * R (2*k) g
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← adj_int _ (s.intertw j),
    Matrix.mul_assoc _ (kronD n g) X, hc, ← Matrix.mul_assoc, Matrix.mul_assoc,
    s.intertw, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

private lemma proj_mul {n : ℕ} (s : SplitRep n) (j k : ℕ) (hj : j ≤ n) :
    proj s j * proj s k = if k = j then proj s j else 0 := by
  by_cases h : k = j
  · subst k
    rw [if_pos rfl,proj,Matrix.mul_assoc,← Matrix.mul_assoc (s.v j)ᴴ, s.iso j hj, Matrix.one_mul]
  · have h0 := offblock s 1 (fun g => by simp) (Ne.symm h)
    rw [Matrix.mul_one] at h0
    rw [if_neg h,proj,proj,Matrix.mul_assoc,← Matrix.mul_assoc (s.v j)ᴴ,h0,Matrix.zero_mul,Matrix.mul_zero]

private lemma proj_trace {n : ℕ} (s : SplitRep n) (j : ℕ) (hj : j ≤ n) :
    (proj s j).trace = dimJ j := by
  rw [proj,Matrix.trace_mul_comm,s.iso j hj,Matrix.trace_one]
  simp [Vn,dimJ]

private lemma proj_sum {n : ℕ} (s : SplitRep n) : ∑ j ∈ range (n+1), proj s j = 1 := by
  let A := ∑ j ∈ range (n+1), proj s j
  have ha : Aᴴ = A := by simp only [A,Matrix.conjTranspose_sum,projH]
  have hi : A * A = A := by
    unfold A
    rw [Matrix.sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [Matrix.mul_sum]
    simp_rw [fun k => proj_mul s j k (Nat.le_of_lt_succ (mem_range.mp hj))]
    simp [hj]
  have ht : A.trace = (1 : Big n).trace := by
    have ho (m : ℕ) : (∑ j ∈ range m, dimJ j) = (m : ℂ)*(m : ℂ) := by
      induction m with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih,dimJ]; push_cast; ring
    unfold A
    rw [Matrix.trace_sum, Matrix.trace_one]
    refine Eq.trans (sum_congr rfl fun j hj => proj_trace s j (Nat.le_of_lt_succ (mem_range.mp hj))) ?_
    simp [ho,TT,Vn]
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((A - 1)ᴴ * (A - 1)).trace = 0
  rw [Matrix.conjTranspose_sub,ha,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
    hi, Matrix.mul_one, Matrix.one_mul,sub_self,zero_sub,Matrix.trace_neg,Matrix.trace_sub,ht,sub_self,neg_zero]

private lemma scalar_block {n : ℕ} (s : SplitRep n) (X : Big n)
    (hc : ∀ g, kronD n g * X = X * kronD n g) (j : ℕ) (hj : j ≤ n) :
    X * proj s j = ((proj s j * X).trace / dimJ j) • proj s j := by
  have ht (g : SU2) : R (2*j) g * ((s.v j)ᴴ * X * s.v j) =
      (s.v j)ᴴ * X * s.v j * R (2*j) g := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← adj_int _ (s.intertw j),
      Matrix.mul_assoc _ (kronD n g) X, hc, ← Matrix.mul_assoc, Matrix.mul_assoc, s.intertw]
    simp only [Matrix.mul_assoc]
  have hs := schur_endomorphism (stdRep (2*j)) (stdRep_isIrreducible _) _ ht
  have he : ((s.v j)ᴴ * X * s.v j).trace = (proj s j * X).trace :=
    Matrix.trace_mul_cycle _ _ _
  rw [he, show ((2*j+1 : ℕ) : ℂ) = dimJ j by simp [dimJ]] at hs
  calc X * proj s j = (∑ k ∈ range (n+1), proj s k) * X * proj s j := by
          rw [proj_sum,Matrix.one_mul]
    _ = _ := by
          rw [Matrix.sum_mul,Matrix.sum_mul, sum_eq_single j]
          · unfold proj
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc X, ← Matrix.mul_assoc (s.v j)ᴴ,
              ← Matrix.mul_assoc (s.v j)ᴴ, hs, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
            rfl
          · intro k _ hne
            unfold proj
            rw [Matrix.mul_assoc,Matrix.mul_assoc, ← Matrix.mul_assoc X, ← Matrix.mul_assoc (s.v k)ᴴ,
              ← Matrix.mul_assoc (s.v k)ᴴ, offblock s X hc hne,Matrix.zero_mul,Matrix.mul_zero]
          · exact fun h => (h (mem_range.mpr (by omega))).elim

private lemma expand_comm {n : ℕ} (s : SplitRep n) (X : Big n)
    (hc : ∀ g, kronD n g * X = X * kronD n g) :
    X = ∑ j ∈ range (n+1), ((proj s j * X).trace / dimJ j) • proj s j := by
  calc X = X * (∑ j ∈ range (n+1), proj s j) := by rw [proj_sum, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      exact sum_congr rfl fun j hj => scalar_block s X hc j (Nat.le_of_lt_succ (mem_range.mp hj))

private noncomputable def avM {n : ℕ} (μ : Measure SU2) (M : SU2 → Big n) : Big n :=
  Matrix.of fun i k => ∫ g, M g i k ∂μ

private lemma Mentry {n : ℕ} {M : SU2 → Big n} (h : Continuous M) (i k : TT n) :
    Continuous fun g => M g i k := (continuous_apply k).comp ((continuous_apply i).comp h)

private lemma avL {n : ℕ} (μ : Measure SU2) [IsProbabilityMeasure μ] (A : Big n)
    (M : SU2 → Big n) (h : Continuous M) :
    A * avM μ M = avM μ (fun g => A * M g) := by
  ext i k
  simp only [Matrix.mul_apply, avM, Matrix.of_apply]
  have hi (r : TT n) : Integrable (fun g => A i r * M g r k) μ :=
    haar_integrable_of_continuous μ (continuous_const.mul (Mentry h r k))
  rw [integral_finsetSum _ fun r _ => hi r]
  simp_rw [integral_const_mul]

private lemma avR {n : ℕ} (μ : Measure SU2) [IsProbabilityMeasure μ] (M : SU2 → Big n)
    (A : Big n) (h : Continuous M) :
    avM μ M * A = avM μ (fun g => M g * A) := by
  ext i k
  simp only [Matrix.mul_apply, avM, Matrix.of_apply]
  have hi (r : TT n) : Integrable (fun g => M g i r * A r k) μ :=
    haar_integrable_of_continuous μ ((Mentry h i r).mul continuous_const)
  rw [integral_finsetSum _ fun r _ => hi r]
  simp_rw [integral_mul_const]

private lemma avTr {n : ℕ} (μ : Measure SU2) [IsProbabilityMeasure μ]
    (M : SU2 → Big n) (h : Continuous M) :
    (avM μ M).trace = ∫ g, (M g).trace ∂μ := by
  simp only [Matrix.trace,Matrix.diag,avM,Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => haar_integrable_of_continuous μ (Mentry h i i)]

private noncomputable def orbitM {n : ℕ} (X : Big n) (g : SU2) : Big n :=
  kronD n g * X * (kronD n g)ᴴ

private lemma orbit_cont {n : ℕ} (X : Big n) : Continuous (orbitM X) := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  have h : Continuous fun g => (kronD n g)ᴴ := by
    simp_rw [← kronD_inv]
    exact (kronD_continuous n).comp continuous_inv
  exact ((kronD_continuous n).mul continuous_const).mul h

private lemma orbit_av {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (X : Big n) :
    avM μ (orbitM X) = ∑ j ∈ range (n+1), ((proj s j * X).trace / dimJ j) • proj s j := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  have hc (g : SU2) : kronD n g * avM μ (orbitM X) = avM μ (orbitM X) * kronD n g := by
    have ha : kronD n g * avM μ (orbitM X) * (kronD n g)ᴴ = avM μ (orbitM X) := by
      rw [avL μ _ _ (orbit_cont X), avR μ (fun h => kronD n g * orbitM X h) _ (continuous_const.mul (orbit_cont X))]
      have he : (fun h => kronD n g * orbitM X h * (kronD n g)ᴴ) = fun h => orbitM X (g*h) := by
        funext h
        simp only [orbitM,kronD_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [he]
      ext i k
      exact integral_mul_left_eq_self (fun h => orbitM X h i k) g
    rw [← Matrix.mul_one (kronD n g * _), ← kronD_conjTranspose_mul_self n g,
      ← Matrix.mul_assoc, ha]
  rw [expand_comm s _ hc]
  refine sum_congr rfl fun j _ => ?_
  rw [avL μ _ _ (orbit_cont X),avTr μ (fun g => proj s j * orbitM X g) (continuous_const.mul (orbit_cont X))]
  have he (g : SU2) : (proj s j * orbitM X g).trace = (proj s j * X).trace := by
    rw [orbitM,← Matrix.mul_assoc,← Matrix.mul_assoc,← proj_comm,
      Matrix.trace_mul_cycle,← Matrix.mul_assoc,kronD_conjTranspose_mul_self,Matrix.one_mul]
  simp_rw [he]
  simp

private noncomputable def rho {ι : Type} (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)

private lemma rho_trace {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (rho v).trace = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [rho, Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,Pi.star_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma rho_cov {ι κ : Type} [Fintype ι] (v : ι → ℂ) (A : Matrix κ ι ℂ) :
    A * rho v * Aᴴ = rho (A *ᵥ v) := by
  rw [rho,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,rho,Matrix.star_mulVec]

private lemma rho_square {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    (rho v * rho w).trace = ((‖dotProduct (star v) w‖ ^ 2 : ℝ) : ℂ) := by
  have h : dotProduct (star w) v = star (dotProduct (star v) w) := by
    simp only [dotProduct,star_sum,Pi.star_apply,star_mul',star_star,mul_comm]
  rw [rho,rho, Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_smul,smul_eq_mul, dotProduct_comm v, h,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

private lemma F_data {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (ψ : Vn n → ℂ) :
    let X : Big n := rho ψ ⊗ₖ rho ψ
    (F μ (stdRep n) ψ : ℂ) =
      ∑ j ∈ range (n+1), (proj s j * X).trace / dimJ j * (proj s j * X).trace := by
  intro X
  have he (g : SU2) : (orbitM X g * X).trace =
      ((‖dotProduct (star ψ) (R n g *ᵥ ψ)‖ ^ 4 : ℝ) : ℂ) := by
    change (((R n g ⊗ₖ R n g) * (rho ψ ⊗ₖ rho ψ) * (R n g ⊗ₖ R n g)ᴴ) *
        (rho ψ ⊗ₖ rho ψ)).trace = _
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,rho_cov,Matrix.trace_mul_comm,rho_square]
    push_cast
    ring
  calc (F μ (stdRep n) ψ : ℂ) = (avM μ (orbitM X) * X).trace := by
          rw [avR μ _ _ (orbit_cont X),avTr μ (fun g => orbitM X g * X) ((orbit_cont X).mul continuous_const)]
          simp_rw [he]
          unfold F
          exact integral_complex_ofReal.symm
    _ = _ := by
          rw [orbit_av μ s, Matrix.sum_mul,Matrix.trace_sum]
          exact sum_congr rfl fun j _ => by rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

private noncomputable def flipM (n : ℕ) : Big n :=
  Matrix.of fun i k => if i.swap = k then 1 else 0

private lemma flipL {n : ℕ} (X : Big n) (p q : TT n) :
    (flipM n * X) p q = X p.swap q := by
  simp [flipM,Matrix.mul_apply]

private lemma flipR {n : ℕ} (X : Big n) (p q : TT n) :
    (X * flipM n) p q = X p q.swap := by
  have hs (i : TT n) : i.swap = q ↔ i = q.swap := Prod.swap_eq_iff_eq_swap
  simp [flipM,Matrix.mul_apply,hs]

private lemma flipk {n : ℕ} (A B : Mat n) :
    flipM n * A ⊗ₖ B = B ⊗ₖ A * flipM n := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [flipL,flipR]
  simp [mul_comm]

private lemma trace_kp {n : ℕ} (s : SplitRep n) (j : ℕ) (hj : j ≤ n) (g : SU2) :
    (proj s j * kronD n g).trace = chi (2*j) g := by
  rw [proj, Matrix.trace_mul_cycle, s.intertw, Matrix.mul_assoc, Matrix.trace_mul_cycle',
    ← Matrix.mul_assoc, s.iso _ hj, Matrix.one_mul]
  rfl

private lemma trace_flip {n : ℕ} (g : SU2) :
    (flipM n * kronD n g).trace = chi n (g*g) := by
  change _ = (R n (g*g)).trace
  rw [R_mul]
  simp only [Matrix.trace,Matrix.diag,flipL]
  simp only [TT,Fintype.sum_prod_type,Prod.swap_prod_mk,kronD,Matrix.kronecker_apply,Matrix.mul_apply,R,mul_comm]

private lemma flip_spec {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (j : ℕ) (hj : j ≤ n) :
    flipM n * proj s j = ((-1 : ℂ)^(n+j)) • proj s j := by
  have hc (g : SU2) : kronD n g * flipM n = flipM n * kronD n g := (flipk (R n g) (R n g)).symm
  let a := fun k => (proj s k * flipM n).trace / dimJ k
  have he (g : SU2) : ∑ k ∈ range (n+1), a k * chi (2*k) g = chi n (g*g) := by
    rw [← trace_flip, expand_comm s (flipM n) hc,Matrix.sum_mul,Matrix.trace_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Matrix.smul_mul,Matrix.trace_smul,trace_kp s k (Nat.le_of_lt_succ (mem_range.mp hk))]
    rfl
  have extract (f : ℕ → ℂ) :
      (∫ g, (∑ k ∈ range (n+1), f k * chi (2*k) g) * star (chi (2*j) g) ∂μ) = f j := by
    simp_rw [sum_mul, mul_assoc]
    have hh (k : ℕ) : Integrable (fun g => f k * (chi (2*k) g * star (chi (2*j) g))) μ :=
      haar_integrable_of_continuous μ (continuous_const.mul
        ((chi_continuous (2*k)).mul (continuous_star.comp (chi_continuous (2*j)))))
    rw [integral_finsetSum _ fun k _ => hh k]
    simp_rw [integral_const_mul,chi_orthonormal]
    simp [hj]
  have hfg : a j = (-1 : ℂ)^(n+j) := by
    have h := extract a
    simp_rw [he,chi_sq_arg] at h
    exact h.symm.trans (extract fun k => (-1 : ℂ)^(n+k))
  exact (scalar_block s _ hc j hj).trans (congrArg (fun z : ℂ => z • proj s j) hfg)

private lemma chi_zero (g : SU2) : chi 0 g = 1 := by
  obtain ⟨h,hh⟩ := su2_conj_diag g
  rw [← chi_conj 0 h g,hh,chi_diagTorus]
  simp

private lemma proj_zero_av {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) : avM μ (kronD n) = proj s 0 := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  have hc (g : SU2) : kronD n g * avM μ (kronD n) = avM μ (kronD n) * kronD n g := by
    rw [avL μ _ _ (kronD_continuous n),avR μ _ _ (kronD_continuous n)]
    simp_rw [← kronD_mul]
    ext i k
    exact (integral_mul_left_eq_self (μ := μ) (fun h => kronD n h i k) g).trans
      (haar_integral_mul_right μ (fun h => kronD n h i k) g).symm
  have hcj (j : ℕ) (hj : j ≤ n) :
      (proj s j * avM μ (kronD n)).trace = if j = 0 then 1 else 0 := by
    rw [avL μ _ _ (kronD_continuous n), avTr μ (fun g => proj s j * kronD n g)
      (continuous_const.mul (kronD_continuous n))]
    simp_rw [trace_kp s j hj]
    simpa [chi_zero] using chi_orthonormal μ (2*j) 0
  rw [expand_comm s _ hc, sum_eq_single 0]
  · rw [hcj 0 (by omega)]
    simp [dimJ]
  · intro j hj hn
    rw [hcj j (Nat.le_of_lt_succ (mem_range.mp hj)),if_neg hn,zero_div,zero_smul]
  · simp

private noncomputable def S_mat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, (1 : ℂ) / 2; (1 : ℂ) / 2, 0]
  | 1 => !![0, -Complex.I / 2; Complex.I / 2, 0]
  | 2 => !![(1 : ℂ) / 2, 0; 0, -(1 : ℂ) / 2]

private noncomputable def J_mat (m : ℕ) (a : Fin 3) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  dStdMat m (S_mat a)

private lemma J_mat_herm (m : ℕ) (a : Fin 3) : (J_mat m a)ᴴ = J_mat m a := by
  rw [J_mat, dStdMat_conjTranspose]
  congr 1
  fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [S_mat, Matrix.conjTranspose_apply])

private lemma J_all (m : ℕ) :
    J_mat m 0 * J_mat m 1 - J_mat m 1 * J_mat m 0 = Complex.I • J_mat m 2 ∧
    J_mat m 1 * J_mat m 2 - J_mat m 2 * J_mat m 1 = Complex.I • J_mat m 0 ∧
    J_mat m 2 * J_mat m 0 - J_mat m 0 * J_mat m 2 = Complex.I • J_mat m 1 ∧
    J_mat m 0 * J_mat m 0 + J_mat m 1 * J_mat m 1 + J_mat m 2 * J_mat m 2 =
      (((m : ℂ) * ((m : ℂ) + 2)) / 4) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
  let Sp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let Sm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  let Jp := dStdMat m Sp
  let Jm := dStdMat m Sm
  let Jz := J_mat m 2
  have hS0 : S_mat 0 = ((1 : ℂ) / 2) • (Sp + Sm) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S_mat, Sp, Sm]
  have hS1 : S_mat 1 = (-Complex.I / 2) • (Sp - Sm) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S_mat, Sp, Sm] <;> ring
  have hJ0 : J_mat m 0 = ((1 : ℂ) / 2) • (Jp + Jm) := by
    rw [J_mat, hS0, dStdMat_smul, dStdMat_add]
  have hJ1 : J_mat m 1 = (-Complex.I / 2) • (Jp - Jm) := by
    have hsub : Sp - Sm = Sp + (-1 : ℂ) • Sm := by ext i j; simp [sub_eq_add_neg]
    rw [J_mat, hS1, hsub, dStdMat_smul, dStdMat_add, dStdMat_smul]
    ext i j; simp [sub_eq_add_neg,Jp,Jm]
  have hJp_apply (i j : Fin (m + 1)) :
      Jp i j = if j.val = i.val + 1 then (Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) : ℂ) else 0 := by
    simp [Jp, dStdMat, Sp]
  have hJm_apply (i j : Fin (m + 1)) :
      Jm i j = if i.val = j.val + 1 then (Real.sqrt ((i.val : ℝ) * (m - j.val : ℝ)) : ℂ) else 0 := by
    simp [Jm, dStdMat, Sm]
  have hJz_apply (i j : Fin (m + 1)) :
      Jz i j = if i = j then (((m : ℂ) - 2 * (i.val : ℂ)) / 2) else 0 := by
    simp only [Jz, J_mat, dStdMat, S_mat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, zero_mul, ite_self, add_zero]
    by_cases hij : i = j
    · subst hij
      simp only [if_pos rfl]
      rw [Nat.cast_sub (by omega : i.val ≤ m)]; ring
    · simp [hij]

  have hJpJm : ∀ i j : Fin (m + 1), (Jp * Jm) i j =
      if i = j then (((m : ℂ) - (i.val : ℂ)) * ((i.val : ℂ) + 1)) else 0 := fun i j => by
    simp only [Matrix.mul_apply, hJp_apply, hJm_apply]
    by_cases hi1 : i.val + 1 < m + 1
    · rw [Finset.sum_eq_single ⟨i.val + 1, hi1⟩]
      · simp only [if_pos rfl]
        by_cases hij : i = j
        · subst hij
          simp only [if_pos rfl]
          have hnn : 0 ≤ ((m : ℝ) - (i.val : ℝ)) * ((i.val : ℝ) + 1) := by
            have : (i.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i.val ≤ m)
            nlinarith
          have hsq : (Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) : ℂ) *
              (Real.sqrt (((i.val + 1 : ℕ) : ℝ) * (m - i.val : ℝ)) : ℂ) =
              (((m : ℂ) - (i.val : ℂ)) * ((i.val : ℂ) + 1)) := by
            rw [← Complex.ofReal_mul, show ((i.val + 1 : ℕ) : ℝ) * (m - i.val : ℝ) =
              (m - i.val : ℝ) * (i.val + 1 : ℝ) by push_cast; ring, Real.mul_self_sqrt hnn]
            push_cast; ring
          exact hsq
        · have hne : ¬ (i.val + 1 = j.val + 1) := fun h => hij (Fin.ext (by omega))
          simp only [if_neg hij, if_neg hne, mul_zero]
      · intro k _ hne
        have hne' : k.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have him : i.val = m := by omega
      have h0 : (∑ k : Fin (m + 1),
          (if k.val = i.val + 1 then (Real.sqrt ((m - i.val : ℝ) * (i.val + 1 : ℝ)) : ℂ) else 0) *
          (if k.val = j.val + 1 then (Real.sqrt ((k.val : ℝ) * (m - j.val : ℝ)) : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have : k.val ≠ i.val + 1 := by omega
          simp [this]
      rw [h0]
      by_cases hij : i = j
      · subst hij; simp [him]
      · simp [hij]
  have hJmJp : ∀ i j : Fin (m + 1), (Jm * Jp) i j =
      if i = j then ((i.val : ℂ) * ((m : ℂ) + 1 - (i.val : ℂ))) else 0 := fun i j => by
    simp only [Matrix.mul_apply, hJp_apply, hJm_apply]
    by_cases hi0 : 1 ≤ i.val
    · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp only [show i.val - 1 + 1 = i.val by omega, if_pos rfl, ↓reduceIte]
        by_cases hij : i = j
        · subst hij
          simp only [if_pos rfl]
          have hnn : 0 ≤ (i.val : ℝ) * ((m : ℝ) - ((i.val - 1 : ℕ) : ℝ)) := by
            have : ((i.val - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i.val - 1 ≤ m)
            nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
          have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
            rw [Nat.cast_sub hi0, Nat.cast_one]
          have hsq : (Real.sqrt ((i.val : ℝ) * (m - ((i.val - 1 : ℕ) : ℝ))) : ℂ) *
              (Real.sqrt ((m - ((i.val - 1 : ℕ) : ℝ)) * (((i.val - 1 : ℕ) : ℝ) + 1)) : ℂ) =
              ((i.val : ℂ) * ((m : ℂ) + 1 - (i.val : ℂ))) := by
            rw [← Complex.ofReal_mul, show (m - ((i.val - 1 : ℕ) : ℝ)) * (((i.val - 1 : ℕ) : ℝ) + 1) =
              (i.val : ℝ) * (m - ((i.val - 1 : ℕ) : ℝ)) by rw [hcast]; ring,
              Real.mul_self_sqrt hnn, hcast]
            push_cast; ring
          exact hsq
        · have hne : ¬ (j.val = i.val) := fun h => hij (Fin.ext (by omega))
          simp only [if_neg hij, if_neg hne, mul_zero]
      · intro k _ hne
        have hne' : i.val ≠ k.val + 1 := fun h => hne (Fin.ext (by dsimp; omega))
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hi0' : i.val = 0 := by omega
      have h0 : (∑ k : Fin (m + 1),
          (if i.val = k.val + 1 then (Real.sqrt ((i.val : ℝ) * (m - k.val : ℝ)) : ℂ) else 0) *
          (if j.val = k.val + 1 then (Real.sqrt ((m - k.val : ℝ) * (k.val + 1 : ℝ)) : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have : i.val ≠ k.val + 1 := by omega
          simp [this]
      rw [h0]
      by_cases hij : i = j
      · subst hij; simp [hi0']
      · simp [hij]
  have hcomm_pm : Jp * Jm - Jm * Jp = (2 : ℂ) • Jz := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hJpJm, hJmJp, hJz_apply]
    split_ifs <;> ring
  have hcomm_zp : Jz * Jp - Jp * Jz = Jp := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, hJz_apply, hJp_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [ite_true]
      split_ifs with h
      · have hcast : (j.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast h
        rw [hcast]; ring
      · ring
    · intro k _ hkj; simp [hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
    · intro k _ hki; simp [hki.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hcomm_zm : Jz * Jm - Jm * Jz = -Jm := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, hJz_apply, hJm_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [ite_true]
      split_ifs with h
      · have hcast : (i.val : ℂ) = (j.val : ℂ) + 1 := by exact_mod_cast h
        rw [hcast]; ring
      · ring
    · intro k _ hkj; simp [hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
    · intro k _ hki; simp [hki.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ0, hJ1]
    have hcalc : ((1 : ℂ) / 2) • (Jp + Jm) * ((-Complex.I / 2) • (Jp - Jm)) -
        ((-Complex.I / 2) • (Jp - Jm)) * (((1 : ℂ) / 2) • (Jp + Jm)) =
        (Complex.I / 2) • (Jp * Jm - Jm * Jp) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub]
      ext i j; simp; ring
    rw [hcalc, hcomm_pm, smul_smul]; congr 1; ring
  · rw [hJ1, hJ0]
    have hcalc : (-Complex.I / 2) • (Jp - Jm) * Jz - Jz * ((-Complex.I / 2) • (Jp - Jm)) =
        (Complex.I / 2) • ((Jz * Jp - Jp * Jz) - (Jz * Jm - Jm * Jz)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
      ext i j; simp; ring
    rw [hcalc, hcomm_zp, hcomm_zm, sub_neg_eq_add, smul_smul]; congr 1; ring
  · rw [hJ0, hJ1]
    have hcalc : Jz * (((1 : ℂ) / 2) • (Jp + Jm)) - (((1 : ℂ) / 2) • (Jp + Jm)) * Jz =
        ((1 : ℂ) / 2) • ((Jz * Jp - Jp * Jz) + (Jz * Jm - Jm * Jz)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
      ext i j; simp; ring
    rw [hcalc, hcomm_zp, hcomm_zm, ← sub_eq_add_neg, smul_smul]
    congr 1; linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · have hxy : J_mat m 0 * J_mat m 0 + J_mat m 1 * J_mat m 1 =
        ((1 : ℂ) / 2) • (Jp * Jm + Jm * Jp) := by
      rw [hJ0,hJ1]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [show -Complex.I / 2 * (-Complex.I / 2) = -1 / 4 by
        linear_combination (1 / 4 : ℂ) * Complex.I_sq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      module
    rw [hxy]
    have hJz2 (i j : Fin (m + 1)) : (Jz * Jz) i j =
        if i = j then (((m : ℂ) - 2 * (i.val : ℂ)) / 2) ^ 2 else 0 := by
      simp only [Matrix.mul_apply, hJz_apply]
      rw [Finset.sum_eq_single i]
      · simp only [if_pos rfl]
        split_ifs <;> ring
      · intro k _ hki; simp [hki.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim
    change _ + Jz * Jz = _
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hJpJm, hJmJp, hJz2]
    split_ifs <;> ring

private lemma J_mat_casimir (m : ℕ) :
    J_mat m 0 * J_mat m 0 + J_mat m 1 * J_mat m 1 + J_mat m 2 * J_mat m 2 =
      (((m : ℂ) * ((m : ℂ) + 2)) / 4) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := (J_all m).2.2.2

private noncomputable def axisY : SU2 :=
  ⟨(Real.sqrt 2 / 2 : ℂ) • !![1,Complex.I;Complex.I,1], by
    have hc : (Real.sqrt 2 : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
          Fin.sum_univ_two,map_ofNat] <;> ring_nf <;> simp [Complex.I_sq,hc] <;> norm_num
    · simp [Matrix.det_fin_two]
      ring_nf
      simp [Complex.I_sq,hc]
      norm_num⟩

private noncomputable def u_axis : Fin 3 → SU2
  | 0 => rotMat (Real.pi / 4)
  | 1 => axisY
  | 2 => 1

private noncomputable def g_axis (a : Fin 3) (t : ℝ) : SU2 :=
  u_axis a * diagTorus (t / 2) * (u_axis a)⁻¹

private lemma u_axis_conj_Sz (a : Fin 3) :
    (u_axis a : Matrix (Fin 2) (Fin 2) ℂ) * S_mat 2 * (u_axis a : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      S_mat a := by
  have hc : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ho : ((1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  fin_cases a
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u_axis,rotMat,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,S_mat,
        Real.cos_pi_div_four,Real.sin_pi_div_four,map_ofNat] <;> ring_nf <;> rw [hc] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u_axis,axisY,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,S_mat,map_ofNat] <;>
      ring_nf <;> simp [hc,Complex.I_sq] <;> ring
  · simp [u_axis,ho]
private lemma hasDerivAt_stdMat_g_axis (m : ℕ) (a : Fin 3) (i j : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => stdMat m (g_axis a t : Matrix (Fin 2) (Fin 2) ℂ) i j)
      ((Complex.I • J_mat m a) i j) 0 := by
  have hdiag_deriv (p q : Fin (m + 1)) :
      HasDerivAt (fun t : ℝ => stdMat m (diagTorus (t / 2) : Matrix (Fin 2) (Fin 2) ℂ) p q)
        ((Complex.I • J_mat m 2) p q) 0 := by
    have hfun : (fun t : ℝ => stdMat m (diagTorus (t / 2) : Matrix (Fin 2) (Fin 2) ℂ) p q) =
        fun t : ℝ => if p = q then
          Complex.exp (((((m : ℤ) - 2 * (p.val : ℤ)) : ℂ) * Complex.I / 2) * (t : ℂ)) else 0 := by
      ext t
      change stdMat m (Matrix.diagonal ![Complex.exp (↑(t/2:ℝ)*Complex.I),
        Complex.exp (-(↑(t/2:ℝ)*Complex.I))]) p q = _
      rw [stdMat_diag, Matrix.diagonal_apply, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        Nat.cast_sub (show p.val ≤ m by omega)]
      split_ifs with hpq
      · congr 1; push_cast; ring
      · rfl
    rw [hfun]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_pos rfl]
      have hd1 : HasDerivAt (fun t : ℝ => ((((m : ℤ) - 2 * (p.val : ℤ)) : ℂ) * Complex.I / 2) * (t : ℂ))
          ((((m : ℤ) - 2 * (p.val : ℤ)) : ℂ) * Complex.I / 2) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
          ((((m : ℤ) - 2 * (p.val : ℤ)) : ℂ) * Complex.I / 2)
      refine (hd1.cexp).congr_deriv ?_
      simp only [J_mat, dStdMat, S_mat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        if_pos rfl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul,
        ite_self, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      rw [Nat.cast_sub (by omega : p.val ≤ m)]; push_cast; ring
    · simp only [if_neg hpq]
      have h0 : (Complex.I • J_mat m 2) p q = 0 := by
        simp [J_mat, dStdMat, S_mat, hpq]
      rw [h0]; exact hasDerivAt_const 0 0
  let U := stdMat m (u_axis a : Matrix (Fin 2) (Fin 2) ℂ)
  have hfun : (fun t : ℝ => stdMat m (g_axis a t : Matrix (Fin 2) (Fin 2) ℂ) i j) =
      fun t : ℝ => ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        U i p * stdMat m (diagTorus (t / 2) : Matrix (Fin 2) (Fin 2) ℂ) p q * Uᴴ q j := by
    ext t
    have hcoe (x y : SU2) : ((x * y : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        (x : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    have hinv : (((u_axis a)⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        (u_axis a : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := rfl
    simp only [g_axis, hcoe, hinv, stdMat_mul, ← stdMat_conjTranspose, Matrix.mul_apply, U]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ => ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        U i p * stdMat m (diagTorus (t / 2) : Matrix (Fin 2) (Fin 2) ℂ) p q * Uᴴ q j)
      (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        U i p * (Complex.I • J_mat m 2) p q * Uᴴ q j) 0 := by
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
    exact ((hdiag_deriv p q).const_mul (U i p)).mul_const (Uᴴ q j)
  refine hd.congr_deriv ?_
  have hmat : U * (Complex.I • J_mat m 2) * Uᴴ = Complex.I • J_mat m a := by
    simp only [U, Matrix.mul_smul, Matrix.smul_mul, J_mat, dStdMat_conj, u_axis_conj_Sz]
  have hent := congrFun (congrFun hmat i) j
  rw [← hent]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_mul]

private noncomputable def J1_mat (n : ℕ) (a : Fin 3) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  J_mat n a ⊗ₖ (1 : Mat n)

private noncomputable def J2_mat (n : ℕ) (a : Fin 3) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  (1 : Mat n) ⊗ₖ J_mat n a

private noncomputable def Jtot_mat (n : ℕ) (a : Fin 3) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  J1_mat n a + J2_mat n a

private lemma hasDerivAt_kronD_g_axis (n : ℕ) (a : Fin 3) (p q : Fin (n + 1) × Fin (n + 1)) :
    HasDerivAt (fun t : ℝ => kronD n (g_axis a t) p q)
      ((Complex.I • Jtot_mat n a) p q) 0 := by
  have hg0 : g_axis a 0 = 1 := by
    have hd0 : diagTorus (0 / 2) = 1 := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagTorus]
    rw [g_axis,hd0,mul_one,mul_inv_cancel]
  have h1 : stdMat n (g_axis a 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [hg0]; exact stdMat_one n
  have hd := (hasDerivAt_stdMat_g_axis n a p.1 q.1).mul (hasDerivAt_stdMat_g_axis n a p.2 q.2)
  refine hd.congr_deriv ?_
  simp only [h1, Jtot_mat, J1_mat, J2_mat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  ring

private lemma Jtot_mul_V (n j : ℕ)
    (V : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (2 * j + 1)) ℂ)
    (hVint : ∀ g : SU2, kronD n g * V = V * stdMat (2 * j) (g : Matrix (Fin 2) (Fin 2) ℂ))
    (a : Fin 3) :
    Jtot_mat n a * V = V * J_mat (2 * j) a := by
  ext p k
  have hfn : (fun t : ℝ => (kronD n (g_axis a t) * V) p k) =
      fun t : ℝ => (V * stdMat (2 * j) (g_axis a t : Matrix (Fin 2) (Fin 2) ℂ)) p k :=
    funext fun t => congrFun (congrFun (hVint (g_axis a t)) p) k
  have hdL : HasDerivAt (fun t : ℝ => (kronD n (g_axis a t) * V) p k)
      ((Complex.I • (Jtot_mat n a * V)) p k) 0 := by
    simp only [Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun q _ =>
      (hasDerivAt_kronD_g_axis n a p q).mul_const (V q k)).congr_deriv ?_
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hdR : HasDerivAt (fun t : ℝ => (V * stdMat (2 * j) (g_axis a t : Matrix (Fin 2) (Fin 2) ℂ)) p k)
      ((Complex.I • (V * J_mat (2 * j) a)) p k) 0 := by
    simp only [Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun r _ =>
      (hasDerivAt_stdMat_g_axis (2 * j) a r k).const_mul (V p r)).congr_deriv ?_
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hfn] at hdL
  have heq := hdL.unique hdR
  simp only [Matrix.smul_apply, smul_eq_mul] at heq
  exact mul_left_cancel₀ Complex.I_ne_zero heq

private noncomputable def C_tot (n : ℕ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  Jtot_mat n 0 * Jtot_mat n 0 + Jtot_mat n 1 * Jtot_mat n 1 + Jtot_mat n 2 * Jtot_mat n 2

private noncomputable def lam (j : ℕ) : ℂ := j * ((j : ℂ)+1)
private noncomputable def sc (n : ℕ) : ℂ := n * ((n : ℂ)+2)/4

private lemma JtH (n : ℕ) (a : Fin 3) : (Jtot_mat n a)ᴴ = Jtot_mat n a := by
  simp only [Jtot_mat,J1_mat,J2_mat, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, J_mat_herm]

private lemma Jtp {n : ℕ} (s : SplitRep n) (j : ℕ) (a : Fin 3) :
    Jtot_mat n a * proj s j = proj s j * Jtot_mat n a := by
  have he := Jtot_mul_V n j _ (s.intertw j) a
  have hf := congrArg Matrix.conjTranspose he
  simp only [Matrix.conjTranspose_mul,JtH,J_mat_herm] at hf
  rw [proj,← Matrix.mul_assoc, he,Matrix.mul_assoc,Matrix.mul_assoc,hf]

private lemma Cp {n : ℕ} (s : SplitRep n) (j : ℕ) :
    C_tot n * proj s j = lam j • proj s j := by
  have hsq (a : Fin 3) : Jtot_mat n a * Jtot_mat n a * s.v j =
      s.v j * (J_mat (2*j) a * J_mat (2*j) a) := by
    rw [Matrix.mul_assoc, Jtot_mul_V n j _ (s.intertw j) a, ← Matrix.mul_assoc,
      Jtot_mul_V n j _ (s.intertw j) a, Matrix.mul_assoc]
  have hCV : C_tot n * s.v j = lam j • s.v j := by
    simp only [C_tot,Matrix.add_mul,hsq,← Matrix.mul_add,J_mat_casimir,Matrix.mul_smul,Matrix.mul_one]
    congr 1
    unfold lam
    push_cast
    ring
  rw [proj,← Matrix.mul_assoc,hCV,Matrix.smul_mul]

private lemma pC {n : ℕ} (s : SplitRep n) (j : ℕ) :
    proj s j * C_tot n = lam j • proj s j := by
  rw [← Cp s j]
  simp only [C_tot, Matrix.add_mul, Matrix.mul_add,Matrix.mul_assoc,← Jtp]
  simp only [← Matrix.mul_assoc,← Jtp]
  simp only [Matrix.mul_assoc,← Jtp]

private lemma sumT (n : ℕ) : ∑ i : Fin 3, Jtot_mat n i * Jtot_mat n i = C_tot n := by
  simp only [C_tot, Fin.sum_univ_three]

private lemma sumA (n : ℕ) : ∑ i : Fin 3, J1_mat n i * J1_mat n i = sc n • (1 : Big n) := by
  simp only [J1_mat,Fin.sum_univ_three,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    ← Matrix.add_kronecker,J_mat_casimir,Matrix.smul_kronecker,Matrix.one_kronecker_one,sc]

private lemma sumB (n : ℕ) : ∑ i : Fin 3, J2_mat n i * J2_mat n i = sc n • (1 : Big n) := by
  simp only [J2_mat,Fin.sum_univ_three,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    ← Matrix.kronecker_add,J_mat_casimir,Matrix.kronecker_smul,Matrix.one_kronecker_one,sc]

private lemma ABcomm (n : ℕ) (i j : Fin 3) :
    J2_mat n i * J1_mat n j = J1_mat n j * J2_mat n i := by
  simp only [J1_mat,J2_mat,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

private lemma Cexpand (n : ℕ) :
    C_tot n = (2 * sc n) • (1 : Big n) + (2 : ℂ) • (∑ i : Fin 3, J1_mat n i * J2_mat n i) := by
  rw [← sumT]
  simp only [Jtot_mat, Matrix.add_mul,Matrix.mul_add,ABcomm,sum_add_distrib,sumA,sumB]
  module

private lemma dotTA (n : ℕ) :
    (∑ i : Fin 3, Jtot_mat n i * J1_mat n i) = (1/2 : ℂ) • C_tot n := by
  rw [Cexpand]
  simp only [Jtot_mat, Matrix.add_mul,ABcomm,sum_add_distrib,sumA]
  module

private lemma dotAT (n : ℕ) :
    (∑ i : Fin 3, J1_mat n i * Jtot_mat n i) = (1/2 : ℂ) • C_tot n := by
  rw [Cexpand]
  simp only [Jtot_mat, Matrix.mul_add,sum_add_distrib,sumA]
  module

private lemma sqcomm {ι : Type} [Fintype ι] (X D B : Matrix ι ι ℂ)
    (q : ℂ) (hq : q*q = -1) (hx : X * D - D * X = q • B)
    (hb : X * B - B * X = (-q) • D) :
    X * X * D - D * (X * X) = (2*q) • (X * B) - D := by
  calc X * X * D - D * (X * X) = X * (X*D - D*X) + (X*D - D*X) * X := by
          simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
          abel
    _ = _ := by
      rw [hx,Matrix.mul_smul,Matrix.smul_mul,show B*X = X*B - (-q) • D by rw [← hb]; abel,
        smul_sub,smul_smul,mul_neg,hq]
      module

private lemma vstep {ι : Type} [Fintype ι] (X Y Z A B D : Matrix ι ι ℂ)
    (p r : ℂ)
    (hL : (X*X+Y*Y+Z*Z) * D = p • D)
    (hR : D * (X*X+Y*Y+Z*Z) = r • D)
    (hx : X*D-D*X = (-Complex.I) • B)
    (hy : Y*D-D*Y = Complex.I • A)
    (hz : Z*D-D*Z = 0)
    (hxb : X*B-B*X = Complex.I • D)
    (hya : Y*A-A*Y = (-Complex.I) • D) :
    (p-r+2) • D = (2*Complex.I) • (Y*A-X*B) := by
  have ex := sqcomm X D B (-Complex.I) (by rw [neg_mul_neg,Complex.I_mul_I]) hx (by simpa using hxb)
  have ey := sqcomm Y D A Complex.I Complex.I_mul_I hy hya
  have ez : Z*Z*D - D*(Z*Z) = 0 := by
    rw [Matrix.mul_assoc,sub_eq_zero.mp hz,← Matrix.mul_assoc Z D,sub_eq_zero.mp hz,Matrix.mul_assoc,sub_self]
  calc (p-r+2) • D = ((X*X+Y*Y+Z*Z)*D-D*(X*X+Y*Y+Z*Z)) + (2:ℂ) • D := by
          rw [hL,hR]
          module
    _ = (X*X*D-D*(X*X))+(Y*Y*D-D*(Y*Y))+(Z*Z*D-D*(Z*Z))+(2:ℂ) • D := by
          simp only [Matrix.add_mul,Matrix.mul_add]
          abel
    _ = _ := by rw [ex,ey,ez]; module

private lemma vector_zero {ι : Type} [Fintype ι] (X Y Z A B D : Matrix ι ι ℂ)
    (p t : ℂ) (hne : t*t-2*t-4*p ≠ 0)
    (hL : (X*X+Y*Y+Z*Z) * D = p • D)
    (hdiv : X*A + Y*B + Z*D = 0)
    (hyz : Y*Z-Z*Y = Complex.I • X) (hzx : Z*X-X*Z = Complex.I • Y)
    (ha : t • A = (2*Complex.I) • (Z*B-Y*D))
    (hb : t • B = (2*Complex.I) • (X*D-Z*A))
    (hd : t • D = (2*Complex.I) • (Y*A-X*B)) : D = 0 := by
  have ee : (t*t) • D = (4*p) • D + (2*t) • D := by
    calc (t*t) • D = (2*Complex.I) • (Y*(t • A)-X*(t • B)) := by
            rw [← smul_smul, hd,Matrix.mul_smul,Matrix.mul_smul,← smul_sub,smul_comm]
      _ = (-4:ℂ) • (Y*(Z*B-Y*D)-X*(X*D-Z*A)) := by
            rw [ha,hb,Matrix.mul_smul,Matrix.mul_smul,← smul_sub,smul_smul,
              show 2*Complex.I*(2*Complex.I) = -4 by linear_combination (4:ℂ) * Complex.I_sq]
      _ = (4:ℂ) • ((X*X+Y*Y+Z*Z)*D) - (4:ℂ) • (Z*(X*A+Y*B+Z*D)) +
          (2:ℂ) • ((2*Complex.I) • (Y*A-X*B)) := by
            have h1 : Y*Z = Z*Y + Complex.I • X := by rw [← hyz]; abel
            have h2 : X*Z = Z*X - Complex.I • Y := by rw [← hzx]; abel
            simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc]
            rw [h1,h2,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul]
            module
      _ = _ := by rw [hL,hdiv,Matrix.mul_zero,← hd]; module
  have h0 : (t*t-2*t-4*p) • D = 0 := by
    rw [sub_smul,sub_smul,ee]; abel
  exact (smul_eq_zero.mp h0).resolve_left hne

private lemma Acomm (n : ℕ) (i j k : Fin 3)
    (h : J_mat n i * J_mat n j - J_mat n j * J_mat n i = Complex.I • J_mat n k) :
    J1_mat n i * J1_mat n j - J1_mat n j * J1_mat n i = Complex.I • J1_mat n k := by
  simp only [J1_mat, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext ⟨p,q⟩ ⟨r,t⟩
  have he := congrFun (congrFun h p) r
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply] at he ⊢
  linear_combination (1 : Mat n) q t * he

private lemma Tcomm (n : ℕ) (i j k : Fin 3)
    (h : J_mat n i * J_mat n j - J_mat n j * J_mat n i = Complex.I • J_mat n k) :
    Jtot_mat n i * Jtot_mat n j - Jtot_mat n j * Jtot_mat n i = Complex.I • Jtot_mat n k := by
  have hb : J2_mat n i * J2_mat n j - J2_mat n j * J2_mat n i = Complex.I • J2_mat n k := by
    simp only [J2_mat, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext ⟨p,q⟩ ⟨r,t⟩
    have he := congrFun (congrFun h q) t
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply] at he ⊢
    linear_combination (1 : Mat n) p r * he
  simp only [Jtot_mat, Matrix.add_mul, Matrix.mul_add, ABcomm,smul_add]
  rw [← Acomm n _ _ _ h,← hb]
  abel

private noncomputable def Dblock {n : ℕ} (s : SplitRep n) (j k : ℕ) (a : Fin 3) : Big n :=
  proj s j * J1_mat n a * proj s k

private lemma DT {n : ℕ} (s : SplitRep n) (j k : ℕ) (a b : Fin 3) :
    Jtot_mat n a * Dblock s j k b - Dblock s j k b * Jtot_mat n a =
    proj s j * (J1_mat n a * J1_mat n b - J1_mat n b * J1_mat n a) * proj s k := by
  unfold Dblock
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Jtp,Matrix.mul_assoc _ (proj s k),← Jtp s k,
    ← Matrix.mul_assoc]
  simp only [Jtot_mat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (J2_mat n a) (J1_mat n b), ABcomm, Matrix.mul_assoc]
  abel

private lemma selection {n : ℕ} (s : SplitRep n) (j k : ℕ) (hj : j ≤ n)
    (hfar : j+1 < k ∨ k+1 < j) (a : Fin 3) : Dblock s j k a = 0 := by
  let X := Jtot_mat n 0
  let Y := Jtot_mat n 1
  let Z := Jtot_mat n 2
  let A := Dblock s j k 0
  let B := Dblock s j k 1
  let D := Dblock s j k 2
  let t := lam j - lam k + 2
  obtain ⟨hxy,hyz,hzx,_⟩ := J_all n
  have comm (r u w : Fin 3) (h : J_mat n r * J_mat n u - J_mat n u * J_mat n r = Complex.I • J_mat n w) :
      Jtot_mat n r * Dblock s j k u - Dblock s j k u * Jtot_mat n r = Complex.I • Dblock s j k w := by
    rw [DT,Acomm n _ _ _ h,Matrix.mul_smul,Matrix.smul_mul]; rfl
  have comm' (r u w : Fin 3) (h : J_mat n r * J_mat n u - J_mat n u * J_mat n r = Complex.I • J_mat n w) :
      Jtot_mat n u * Dblock s j k r - Dblock s j k r * Jtot_mat n u = (-Complex.I) • Dblock s j k w := by
    rw [DT,← neg_sub (J1_mat n r * _) _, Acomm n _ _ _ h,Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_smul,Matrix.smul_mul,neg_smul]; rfl
  have diag (r : Fin 3) :
      Jtot_mat n r * Dblock s j k r - Dblock s j k r * Jtot_mat n r = 0 := by
    rw [DT,sub_self,Matrix.mul_zero,Matrix.zero_mul]
  have hl (r : Fin 3) : C_tot n * Dblock s j k r = lam j • Dblock s j k r := by
    rw [Dblock,← Matrix.mul_assoc,← Matrix.mul_assoc,Cp,Matrix.smul_mul,Matrix.smul_mul]
  have hr (r : Fin 3) : Dblock s j k r * C_tot n = lam k • Dblock s j k r := by
    rw [Dblock,Matrix.mul_assoc,pC,Matrix.mul_smul]
  have cyc1 : Y*Y+Z*Z+X*X = C_tot n := by unfold X Y Z C_tot; abel
  have cyc2 : Z*Z+X*X+Y*Y = C_tot n := by unfold X Y Z C_tot; abel
  have ha : t • A = (2*Complex.I) • (Z*B-Y*D) :=
    vstep Y Z X B D A (lam j) (lam k) (by rw [cyc1]; exact hl _) (by rw [cyc1]; exact hr _)
      (comm' _ _ _ hxy) (comm _ _ _ hzx) (diag 0) (comm _ _ _ hyz) (comm' _ _ _ hyz)
  have hb : t • B = (2*Complex.I) • (X*D-Z*A) :=
    vstep Z X Y D A B (lam j) (lam k) (by rw [cyc2]; exact hl _) (by rw [cyc2]; exact hr _)
      (comm' _ _ _ hyz) (comm _ _ _ hxy) (diag 1) (comm _ _ _ hzx) (comm' _ _ _ hzx)
  have hd : t • D = (2*Complex.I) • (Y*A-X*B) :=
    vstep X Y Z A B D (lam j) (lam k) (hl 2) (hr 2)
      (comm' _ _ _ hzx) (comm _ _ _ hyz) (diag 2) (comm _ _ _ hxy) (comm' _ _ _ hxy)
  have hdiv : X*A+Y*B+Z*D = 0 := by
    have he : (∑ b : Fin 3, Jtot_mat n b * Dblock s j k b) =
        proj s j * (∑ b : Fin 3, Jtot_mat n b * J1_mat n b) * proj s k := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [Dblock,← Matrix.mul_assoc,← Matrix.mul_assoc,Jtp,Matrix.mul_assoc (proj s j)]
    rw [dotTA,Matrix.mul_smul,pC,smul_smul,Matrix.smul_mul,proj_mul s j k hj,
      if_neg (show k ≠ j by omega),smul_zero] at he
    rw [Fin.sum_univ_three] at he
    exact he
  have hn : t*t-2*t-4*lam j ≠ 0 := by
    have he : t*t-2*t-4*lam j =
        ((j:ℂ)-(k+1))*((j:ℂ)+1-k)*(j+k)*(j+k+2) := by unfold t lam; ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (by exact_mod_cast (show j ≠ k+1 by omega)))
      (sub_ne_zero.mpr (by exact_mod_cast (show j+1 ≠ k by omega))))
      (by exact_mod_cast (show j+k ≠ 0 by omega))) (by exact_mod_cast (show j+k+2 ≠ 0 by omega))
  have hD := vector_zero X Y Z A B D (lam j) t hn (hl 2) hdiv
    (Tcomm n _ _ _ hyz) (Tcomm n _ _ _ hzx) ha hb hd
  have hA := comm _ _ _ hyz
  have hB := comm' _ _ _ hzx
  change Dblock s j k 2 = 0 at hD
  rw [hD,Matrix.mul_zero,Matrix.zero_mul,sub_self] at hA hB
  fin_cases a
  · exact (smul_eq_zero.mp hA.symm).resolve_left Complex.I_ne_zero
  · exact (smul_eq_zero.mp hB.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · exact hD

private noncomputable def sand (n : ℕ) : Big n →ₗ[ℂ] Big n where
  toFun X := ∑ a : Fin 3, J1_mat n a * X * J1_mat n a
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul,sum_add_distrib]
  map_smul' c X := by simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sum,RingHom.id_apply]

private lemma sand_eq {n : ℕ} (X : Big n) :
    sand n X = ∑ a : Fin 3, J1_mat n a * X * J1_mat n a := rfl

private lemma sand_one (n : ℕ) : sand n 1 = sc n • (1 : Big n) := by
  simp only [sand_eq,Matrix.mul_one,sumA]

private lemma sand_A_aux {n : ℕ} (a b c : Fin 3)
    (hab : J1_mat n a * J1_mat n b - J1_mat n b * J1_mat n a = Complex.I • J1_mat n c)
    (hab_bc : J1_mat n b * J1_mat n c - J1_mat n c * J1_mat n b = Complex.I • J1_mat n a)
    (hca : J1_mat n c * J1_mat n a - J1_mat n a * J1_mat n c = Complex.I • J1_mat n b)
    (hs : J1_mat n a * J1_mat n a + J1_mat n b * J1_mat n b + J1_mat n c * J1_mat n c =
      sc n • (1 : Big n)) :
    J1_mat n a * J1_mat n a * J1_mat n a + J1_mat n b * J1_mat n a * J1_mat n b +
      J1_mat n c * J1_mat n a * J1_mat n c = (sc n - 1) • J1_mat n a := by
  let X := J1_mat n a
  let Y := J1_mat n b
  let Z := J1_mat n c
  have hy : Y * X = X * Y - Complex.I • Z := by
    change X * Y - Y * X = Complex.I • Z at hab
    rw [← hab]; abel
  have hz : Z * X = X * Z + Complex.I • Y := by
    change Z * X - X * Z = Complex.I • Y at hca
    rw [← hca]; abel
  have hbc : Y*Z-Z*Y = Complex.I • X := by
    exact hab_bc
  change X*X*X+Y*X*Y+Z*X*Z = (sc n - 1) • X
  calc X*X*X+Y*X*Y+Z*X*Z = X*(X*X+Y*Y+Z*Z) + Complex.I • (Y*Z-Z*Y) := by
          rw [hy,hz,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
          simp only [Matrix.mul_add,Matrix.mul_assoc,smul_sub]
          abel
    _ = _ := by
          change X * (J1_mat n a * J1_mat n a + J1_mat n b * J1_mat n b + J1_mat n c * J1_mat n c) + _ = _
          rw [hs,hbc,Matrix.mul_smul,Matrix.mul_one,smul_smul,Complex.I_mul_I]
          module

set_option maxHeartbeats 1000000 in
private lemma sand_A (n : ℕ) (i : Fin 3) : sand n (J1_mat n i) = (sc n - 1) • J1_mat n i := by
  obtain ⟨hxy,hyz,hzx,_⟩ := J_all n
  have xy := Acomm n _ _ _ hxy
  have yz := Acomm n _ _ _ hyz
  have zx := Acomm n _ _ _ hzx
  have h := sumA n
  rw [Fin.sum_univ_three] at h
  rw [sand_eq,Fin.sum_univ_three]
  have rot (A B C : Big n) : A+B+C = B+C+A := by rw [add_assoc,add_comm]
  fin_cases i
  · exact sand_A_aux 0 1 2 xy yz zx h
  · refine Eq.trans (rot _ _ _) ?_
    exact sand_A_aux 1 2 0 yz zx xy ((rot _ _ _).symm.trans h)
  · refine Eq.trans (rot _ _ _).symm ?_
    exact sand_A_aux 2 0 1 zx xy yz ((rot _ _ _).trans h)

private lemma sand_C (n : ℕ) :
    sand n (C_tot n) = (sc n - 1) • C_tot n + (2*sc n) • (1 : Big n) := by
  have h (a : Fin 3) :
      sand n (J1_mat n a * J2_mat n a) = (sc n - 1) • (J1_mat n a * J2_mat n a) := by
    rw [← Matrix.smul_mul,← sand_A, sand_eq, sand_eq,Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc,Matrix.mul_assoc (J1_mat n a) (J2_mat n a),ABcomm]
    simp only [Matrix.mul_assoc]
  rw [Cexpand,map_add,map_smul,map_smul,map_sum,sand_one]
  simp_rw [h,← smul_sum]
  module

private lemma sand_diag {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (j : ℕ) (hj : j ≤ n) :
    proj s j * sand n (proj s j) = (lam j/4) • proj s j := by
  have hs := flip_spec μ s j hj
  have hs' : proj s j * flipM n = ((-1:ℂ)^(n+j)) • proj s j := by
    have hm := congrArg Matrix.conjTranspose hs
    have hf : (flipM n)ᴴ = flipM n := by
      ext ⟨i,k⟩ ⟨j,l⟩
      simp [Matrix.conjTranspose_apply,flipM,and_comm,eq_comm]
    simpa only [Matrix.conjTranspose_mul,hf,projH,Matrix.conjTranspose_smul,star_pow,star_neg,star_one]
      using hm
  have hhalf (a : Fin 3) :
      proj s j * J1_mat n a * proj s j = (1/2:ℂ) • (proj s j * Jtot_mat n a) := by
    have hf : flipM n * J1_mat n a = J2_mat n a * flipM n := flipk _ _
    have eq : proj s j * J1_mat n a * proj s j = proj s j * J2_mat n a * proj s j := by
      have h0 := congrArg (fun M : Big n => proj s j * M * proj s j) hf
      rw [← Matrix.mul_assoc,hs',Matrix.smul_mul,Matrix.smul_mul,
        ← Matrix.mul_assoc (proj s j) (J2_mat n a), Matrix.mul_assoc _ (flipM n),hs,
        Matrix.mul_smul] at h0
      exact (smul_right_injective _ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))) h0
    have he : proj s j * J1_mat n a * proj s j + proj s j * J2_mat n a * proj s j =
        proj s j * Jtot_mat n a := by
      rw [← Matrix.add_mul,← Matrix.mul_add, ← show Jtot_mat n a = J1_mat n a + J2_mat n a from rfl,
        Matrix.mul_assoc,Jtp,← Matrix.mul_assoc,proj_mul s j j hj,if_pos rfl]
    rw [← he,← eq]
    module
  rw [sand_eq,Matrix.mul_sum]
  calc (∑ i : Fin 3, proj s j * (J1_mat n i * proj s j * J1_mat n i)) =
        (1/2:ℂ) • (proj s j * (∑ i : Fin 3, Jtot_mat n i * J1_mat n i)) := by
          rw [Matrix.mul_sum,smul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hhalf,Matrix.smul_mul,Matrix.mul_assoc]
    _ = _ := by rw [dotTA,Matrix.mul_smul,pC]; module

private lemma sand_far {n : ℕ} (s : SplitRep n) (j k : ℕ) (hj : j ≤ n)
    (hfar : j+1 < k ∨ k+1 < j) : proj s j * sand n (proj s k) = 0 := by
  rw [sand_eq,Matrix.mul_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show proj s j * J1_mat n a * proj s k = 0 from
    selection s j k hj hfar a, Matrix.zero_mul]

private noncomputable def up (n j : ℕ) : ℂ :=
  (j+1:ℂ)*(((n:ℂ)+1)^2-((j:ℂ)+1)^2)
private noncomputable def dn (n j : ℕ) : ℂ :=
  (j:ℂ)*(((n:ℂ)+1)^2-(j:ℂ)^2)
private noncomputable def mid (n j : ℕ) : ℂ :=
  dimJ j * (4*sc n - lam j)

private lemma sand_project {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (j : ℕ) (hj : j < n) (X : Big n) (g : ℕ → ℂ)
    (hx : ∀ k ≤ n, X * proj s k = g k • proj s k) :
    (4*dimJ j) • (proj s j * sand n X) =
      (dn n j * g (j-1) + dimJ j * lam j * g j + up n j * g (j+1)) • proj s j := by
  let a := g (j+1) - g (j-1)
  let b := (j+1:ℂ)*(j+2:ℂ)*g (j-1) - (j:ℂ)*(j-1:ℂ)*g (j+1)
  let d := 2 * dimJ j
  let c := d*g j - a*lam j - b
  let Y : Big n := d • X - a • C_tot n - b • (1 : Big n) - c • proj s j
  have hz : proj s j * sand n Y = 0 := by
    have hey : Y = ∑ k ∈ range (n+1), Y * proj s k := by rw [← Matrix.mul_sum, proj_sum,Matrix.mul_one]
    rw [hey,map_sum,Matrix.mul_sum]
    refine sum_eq_zero fun k hk => ?_
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hscale : Y * proj s k =
        (d*g k - a*lam k - b - if k=j then c else 0) • proj s k := by
      unfold Y
      rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.smul_mul,Matrix.smul_mul,hx k hkn,Cp,Matrix.one_mul,proj_mul s j k hj.le]
      split_ifs with h
      · subst k; module
      · module
    rw [hscale,map_smul,Matrix.mul_smul]
    by_cases h : j+1 < k ∨ k+1 < j
    · rw [sand_far s j k hj.le h,smul_zero]
    have he : d*g k - a*lam k - b - (if k=j then c else 0) = 0 := by
      rcases (show k = j ∨ k = j+1 ∨ k+1 = j by omega) with he|he|he
      · subst k
        rw [if_pos rfl]
        unfold c
        ring
      · subst k
        rw [if_neg (by omega)]
        unfold a b d dimJ lam
        push_cast
        ring
      · subst j
        rw [if_neg (by omega)]
        unfold a b d dimJ lam
        rw [Nat.add_sub_cancel]
        push_cast
        ring
    rw [he, zero_smul]
  have hy : d • (proj s j * sand n X) =
      (a*((sc n-1)*lam j + 2*sc n) + b*sc n + c*(lam j/4)) • proj s j := by
    unfold Y at hz
    simp only [map_sub,map_smul,Matrix.mul_sub,Matrix.mul_smul,sand_C,sand_one,Matrix.mul_add,
      Matrix.mul_one,pC,sand_diag μ s j hj.le] at hz
    rw [sub_eq_zero] at hz
    rw [sub_eq_iff_eq_add] at hz
    rw [sub_eq_iff_eq_add] at hz
    rw [hz]
    module
  rw [show 4*dimJ j = 2*d by unfold d; ring, ← smul_smul,hy,smul_smul]
  congr 1
  unfold c b a d up dn dimJ lam sc
  ring

private lemma tensor_ind {n : ℕ} {P : Big n → Prop} (X : Big n)
    (ha : ∀ A B, P A → P B → P (A+B)) (hk : ∀ A B : Mat n, P (A ⊗ₖ B)) : P X := by
  refine Matrix.induction_on X ha ?_
  rintro ⟨p,q⟩ ⟨i,k⟩ x
  simpa only [Matrix.single_kronecker_single,mul_one] using
    hk (Matrix.single p i x) (Matrix.single q k 1)

private noncomputable def pt (n : ℕ) : Big n →ₗ[ℂ] Big n where
  toFun X := Matrix.of fun p q => X (p.1,q.2) (q.1,p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pt_k {n : ℕ} (A B : Mat n) : pt n (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

private lemma trace_pt {n : ℕ} (X Y : Big n) :
    (X * pt n Y).trace = (pt n X * Y).trace := by
  induction X using tensor_ind with
  | ha X X' h h' => rw [Matrix.add_mul,map_add,Matrix.add_mul,Matrix.trace_add,Matrix.trace_add,h,h']
  | hk A B =>
    induction Y using tensor_ind with
    | ha Y Y' h h' => rw [map_add,Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,h,h']
    | hk C D =>
      rw [pt_k,pt_k,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
        Matrix.trace_kronecker,Matrix.trace_kronecker,← Matrix.trace_transpose (B*Dᵀ),
        Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.trace_mul_comm D]

private noncomputable def Wt (n : ℕ) : Big n := (1 : Mat n) ⊗ₖ R n weylJ

private lemma Wt_unit (n : ℕ) : (Wt n)ᴴ * Wt n = 1 := by
  simp only [Wt,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,R_unit,Matrix.one_mul, Matrix.one_kronecker_one]

private noncomputable def revB {n : ℕ} (B : Mat n) : Mat n :=
  R n weylJ * Bᵀ * (R n weylJ)ᴴ

private noncomputable def crossM (n : ℕ) : Big n →ₗ[ℂ] Big n where
  toFun X := Wt n * pt n X * (Wt n)ᴴ
  map_add' X Y := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

private lemma cross_def {n : ℕ} (X : Big n) : crossM n X = Wt n * pt n X * (Wt n)ᴴ := rfl

private lemma cross_k {n : ℕ} (A B : Mat n) : crossM n (A ⊗ₖ B) = A ⊗ₖ revB B := by
  rw [cross_def,pt_k,Wt,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

private lemma cross_trace {n : ℕ} (X Y : Big n) :
    (X * crossM n Y).trace = (pt n ((Wt n)ᴴ * X * Wt n) * Y).trace := by
  rw [cross_def,← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_pt]

private lemma cross_isom {n : ℕ} (X Y : Big n) :
    (crossM n X * crossM n Y).trace = (X*Y).trace := by
  rw [cross_trace,cross_def,← Matrix.mul_assoc,← Matrix.mul_assoc,Wt_unit,Matrix.one_mul,
    Matrix.mul_assoc,Wt_unit,Matrix.mul_one,show pt n (pt n X) = X from rfl]

private lemma revB_mul {n : ℕ} (A B : Mat n) : revB (A*B) = revB B * revB A := by
  unfold revB
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (R n weylJ)ᴴ, R_unit,Matrix.mul_one,Matrix.mul_assoc (R n weylJ) Bᵀ]

private lemma cross_act {n : ℕ} (A B D E : Mat n) (X : Big n) :
    crossM n ((A ⊗ₖ B) * X * (D ⊗ₖ E)) = (A ⊗ₖ revB E) * crossM n X * (D ⊗ₖ revB B) := by
  induction X using tensor_ind with
  | ha X Y hx hy =>
    rw [Matrix.mul_add,Matrix.add_mul,map_add,hx,hy,map_add,Matrix.mul_add,Matrix.add_mul]
  | hk F G =>
    simp only [← Matrix.mul_kronecker_mul,cross_k,revB_mul,Matrix.mul_assoc]

private lemma revB_one (n : ℕ) : revB (1 : Mat n) = 1 := by
  rw [revB,Matrix.transpose_one,Matrix.mul_one,R_unit']

private lemma WR (n : ℕ) (g : SU2) :
    R n weylJ * (R n g).map star = R n g * R n weylJ := by
  unfold R
  rw [stdMat_map_conj,← stdMat_mul,← stdMat_mul,weylJ_conj]

private lemma revB_R (n : ℕ) (g : SU2) : revB (R n g) = R n g⁻¹ := by
  have h : (R n g⁻¹).map star = (R n g)ᵀ := by
    rw [R_inv]
    ext i j; simp [Matrix.map_apply]
  rw [revB,← h,WR,Matrix.mul_assoc,R_unit',Matrix.mul_one]

private lemma cross_comm {n : ℕ} (s : SplitRep n) (j : ℕ) (g : SU2) :
    kronD n g * crossM n (proj s j) = crossM n (proj s j) * kronD n g := by
  have he : (R n g ⊗ₖ R n g) * proj s j * (R n g⁻¹ ⊗ₖ R n g⁻¹) = proj s j := by
    change kronD n g * proj s j * kronD n g⁻¹ = _
    rw [proj_comm,Matrix.mul_assoc,← kronD_mul,mul_inv_cancel,kronD_one,Matrix.mul_one]
  have hc := cross_act (R n g) (R n g) (R n g⁻¹) (R n g⁻¹) (proj s j)
  rw [he,revB_R,revB_R,inv_inv] at hc
  change _ = kronD n g * crossM n (proj s j) * kronD n g⁻¹ at hc
  calc kronD n g * crossM n (proj s j) =
      (kronD n g * crossM n (proj s j) * kronD n g⁻¹) * kronD n g := by
        rw [Matrix.mul_assoc,← kronD_mul,inv_mul_cancel,kronD_one,Matrix.mul_one]
    _ = _ := by rw [← hc]

private lemma cross_base {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) :
    pt n ((Wt n)ᴴ * proj s 0 * Wt n) = (1 / ((n+1:ℕ) : ℂ)) • flipM n := by
  have he (g : SU2) : (Wt n)ᴴ * kronD n g * Wt n = R n g ⊗ₖ (R n g).map star := by
    change (Wt n)ᴴ * (R n g ⊗ₖ R n g) * Wt n = _
    rw [Wt,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,← WR,
      ← Matrix.mul_assoc,R_unit,Matrix.one_mul]
  rw [← proj_zero_av μ s,avL μ _ _ (kronD_continuous n),
    avR μ (fun g => (Wt n)ᴴ * kronD n g) _ (continuous_const.mul (kronD_continuous n))]
  simp_rw [he]
  ext ⟨i,j⟩ ⟨k,l⟩
  change (∫ g, R n g i k * star (R n g l j) ∂μ) = _
  have hh : (∫ g, R n g i k * star (R n g l j) ∂μ) =
      if i = l ∧ k = j then 1 / ((n+1:ℕ) : ℂ) else 0 :=
    schur_matrix_entries_same μ (stdRep n) (stdMat_continuous n) (stdRep_isIrreducible n) i k l j
  rw [hh]
  simp [flipM, and_comm,eq_comm]

private lemma revB_J (n : ℕ) (a : Fin 3) : revB (J_mat n a) = -J_mat n a := by
  have ht : (J_mat n a)ᵀ = (J_mat n a).map star := by
    calc (J_mat n a)ᵀ = ((J_mat n a)ᴴ)ᵀ := by rw [J_mat_herm]
      _ = _ := rfl
  have hw : (weylJ : Matrix (Fin 2) (Fin 2) ℂ) * (S_mat a).map star *
      (weylJ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = (-1:ℂ) • S_mat a := by
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.map_apply,Matrix.conjTranspose_apply,
        Matrix.smul_apply,smul_eq_mul] <;>
      simp [weylJ,S_mat,Complex.star_def] <;> ring
  rw [revB,ht,J_mat,dStdMat_map_conj]
  unfold R
  rw [dStdMat_conj,hw,dStdMat_smul,neg_one_smul]

private lemma cross_equation {n : ℕ} (s : SplitRep n) (l : ℕ) :
    let G := crossM n (proj s l)
    lam l • G = (2*sc n) • G - C_tot n * G + (2:ℂ) • sand n G := by
  intro G
  have hc (a : Fin 3) : G * Jtot_mat n a = Jtot_mat n a * G := by
    have he : G = _ := expand_comm s _ (cross_comm s l)
    rw [he,Matrix.sum_mul,Matrix.mul_sum]
    exact sum_congr rfl fun j _ => by rw [Matrix.smul_mul,Matrix.mul_smul,Jtp]
  have hAB (i : Fin 3) :
      crossM n (J1_mat n i * J2_mat n i * proj s l) = -(J1_mat n i * G * J2_mat n i) := by
    have hh : J1_mat n i * J2_mat n i = J_mat n i ⊗ₖ J_mat n i := by
      rw [J1_mat,J2_mat,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [hh,← Matrix.mul_one (J_mat n i ⊗ₖ J_mat n i * proj s l),
      ← Matrix.one_kronecker_one (m := Vn n) (n := Vn n),cross_act,revB_one,revB_J]
    have hz : (1:Mat n) ⊗ₖ (-J_mat n i) = -J2_mat n i := by
      ext ⟨j,k⟩ ⟨r,t⟩; simp [J2_mat]
    rw [hz,Matrix.mul_neg]
    rfl
  have he (a : Fin 3) : J1_mat n a * G * J2_mat n a =
      J1_mat n a * Jtot_mat n a * G - J1_mat n a * G * J1_mat n a := by
    have h : J2_mat n a = Jtot_mat n a - J1_mat n a := by unfold Jtot_mat; abel
    rw [h,Matrix.mul_sub,Matrix.mul_assoc,hc,← Matrix.mul_assoc]
  calc lam l • G = crossM n (C_tot n * proj s l) := by rw [Cp,map_smul]
    _ = (2*sc n) • G + (2:ℂ) • ∑ i : Fin 3, -(J1_mat n i * G * J2_mat n i) := by
        rw [Cexpand,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.sum_mul,
          map_add,map_smul,map_smul,map_sum]
        simp_rw [hAB]
        rfl
    _ = _ := by
        simp_rw [he, sum_neg_distrib,sum_sub_distrib,← Matrix.sum_mul,dotAT,Matrix.smul_mul]
        rw [sand_eq]
        module

private noncomputable def coef {n : ℕ} (s : SplitRep n) (l j : ℕ) : ℂ :=
  (proj s j * crossM n (proj s l)).trace / dimJ j

private lemma coef_start {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (l : ℕ) (hl : l ≤ n) :
    coef s l 0 = dimJ l * ((-1:ℂ)^(n+l) / (n+1:ℂ)) := by
  rw [coef,cross_trace,cross_base μ s,Matrix.smul_mul,flip_spec μ s l hl,Matrix.trace_smul,
    Matrix.trace_smul,proj_trace s l hl]
  simp only [smul_eq_mul,dimJ,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  ring

private lemma coef_rec {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (l j : ℕ) (hj : j < n) :
    2*dimJ j * lam l * coef s l j =
      dn n j * coef s l (j-1) + mid n j * coef s l j + up n j * coef s l (j+1) := by
  let G := crossM n (proj s l)
  let f := coef s l
  have hc (k : ℕ) (hk : k ≤ n) : G * proj s k = f k • proj s k :=
    scalar_block s _ (cross_comm s l) k hk
  have ht : proj s j * G = f j • proj s j := by
    have he := expand_comm s _ (cross_comm s l)
    change G = ∑ k ∈ range (n+1), f k • proj s k at he
    rw [he,Matrix.mul_sum,sum_eq_single j]
    · rw [Matrix.mul_smul,proj_mul s j j hj.le,if_pos rfl]
    · intro k _ hk
      rw [Matrix.mul_smul,proj_mul s j k hj.le, if_neg hk,smul_zero]
    · simp [hj.le]
  have hb := sand_project μ s j hj G f hc
  have hh : lam l • (proj s j * G) =
      (2*sc n) • (proj s j * G) - lam j • (proj s j * G) + (2 : ℂ) • (proj s j * sand n G) := by
    have he : lam l • G = (2*sc n) • G - C_tot n * G + (2:ℂ) • sand n G := cross_equation s l
    rw [← Matrix.mul_smul,he,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      ← Matrix.mul_assoc,pC,Matrix.smul_mul,Matrix.mul_smul]
  rw [ht] at hh
  have hz : (2*dimJ j * lam l * f j) • proj s j =
      (dn n j * f (j-1) + mid n j * f j + up n j * f (j+1)) • proj s j := by
    rw [mul_assoc (2*dimJ j) (lam l) (f j),← smul_smul,← smul_smul (lam l) (f j),hh,
      smul_add,smul_smul (2*dimJ j) (2:ℂ),
      show 2*dimJ j * 2 = 4*dimJ j by ring,hb,mid]
    module
  have hn : proj s j ≠ 0 := fun h => dim_ne j (by rw [← proj_trace s j hj.le,h,Matrix.trace_zero])
  exact (smul_left_injective ℂ hn) hz

private noncomputable def binP (j k : ℕ) : ℂ := (j.choose k : ℂ) * ((j+k).choose k : ℂ)

private lemma chooseR (m k : ℕ) :
    (m.choose (k+1) : ℂ) * (k+1:ℂ) = (m.choose k : ℂ) * ((m:ℂ)-k) := by
  by_cases hk : k ≤ m
  · have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq m k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk] at h
    push_cast at h
    exact h
  simp [Nat.choose_eq_zero_of_lt (show m < k by omega),
    Nat.choose_eq_zero_of_lt (show m < k+1 by omega)]

private lemma chooseD (m k : ℕ) :
    ((m+1).choose (k+1) : ℂ) * (k+1:ℂ) = (m+1:ℂ) * (m.choose k : ℂ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm

private lemma chooseL (m k : ℕ) :
    ((m+1).choose k : ℂ) * (m+1-k:ℂ) = (m.choose k : ℂ) * (m+1:ℂ) := by
  by_cases hk : k ≤ m+1
  · have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_mul_succ_eq m k).symm
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk] at h
    push_cast at h
    exact h
  simp [Nat.choose_eq_zero_of_lt (show m < k by omega),
    Nat.choose_eq_zero_of_lt (show m+1 < k by omega)]

private lemma binP_succ (j k : ℕ) :
    (k+1:ℂ)^2 * binP j (k+1) = (lam j - lam k) * binP j k := by
  unfold binP lam
  rw [show j+(k+1)=j+k+1 by omega]
  have h := chooseD (j+k) k
  push_cast at h
  linear_combination (k+1:ℂ) * (((j+k+1).choose (k+1)):ℂ) * chooseR j k +
    ((j:ℂ)-k) * (j.choose k:ℂ) * h

private lemma binP_next (j k : ℕ) :
    (k+1:ℂ)^2 * binP (j+1) (k+1) = (j+k+1:ℂ)*(j+k+2:ℂ)*binP j k := by
  unfold binP
  rw [show j+1+(k+1)=j+k+1+1 by omega]
  have h := chooseD (j+k+1) k
  have l := chooseL (j+k) k
  push_cast at h l
  linear_combination (k+1:ℂ) * (((j+k+1+1).choose (k+1)):ℂ) * chooseD j k +
    (j+1:ℂ) * (j.choose k:ℂ) * h + (j+k+2:ℂ) * (j.choose k:ℂ) * l

private lemma binP_prev (j k : ℕ) :
    (k+1:ℂ)^2 * binP j (k+1) = (j-k:ℂ)*(j+1-k:ℂ)*binP (j+1) k := by
  unfold binP
  rw [show j+(k+1)=j+k+1 by omega,show j+1+k=j+k+1 by omega]
  have h := chooseR (j+k+1) k
  push_cast at h
  linear_combination (k+1:ℂ) * (((j+k+1).choose (k+1)):ℂ) * chooseR j k +
    (j-k:ℂ)*(j.choose k:ℂ)*h - (j-k:ℂ)*(((j+k+1).choose k):ℂ) * chooseL j k

private lemma binP_nonzero (n k : ℕ) (hk : k ≤ n) : binP n k ≠ 0 := by
  unfold binP
  exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos hk).ne')
    (by exact_mod_cast (Nat.choose_pos (show k ≤ n+k by omega)).ne')

set_option maxHeartbeats 1200000 in
private lemma bin_root (n j k : ℕ) :
    mid n j * binP j (k+1) - dn n j * binP (j-1) (k+1) - up n j * binP (j+1) (k+1) =
      2*dimJ j * (lam (k+1) * binP j (k+1) +
        ((k+1:ℂ)^2 - (n+1:ℂ)^2) * binP j k) := by
  have hp : (k+1:ℂ)^2 * (dn n j * binP (j-1) (k+1)) =
      dn n j * ((j-k:ℂ)*(j-k-1:ℂ)*binP j k) := by
    cases j with
    | zero => simp [dn]
    | succ j =>
      rw [Nat.add_sub_cancel, mul_left_comm, binP_prev]
      push_cast
      ring
  apply mul_left_cancel₀ (show (k+1:ℂ)^2 ≠ 0 from pow_ne_zero _ (by exact_mod_cast (show k+1 ≠ 0 by omega)))
  rw [mul_sub, mul_sub,hp, mul_left_comm _ (mid n j),mul_left_comm _ (up n j),binP_next,
    mul_left_comm _ (2*dimJ j),mul_add ((k+1:ℂ)^2) (lam (k+1)*binP j (k+1)),
    mul_left_comm _ (lam (k+1)),binP_succ]
  unfold mid up dn dimJ sc lam
  push_cast
  ring

private noncomputable def ratW (n l k : ℕ) : ℂ :=
  (-1:ℂ)^(n+l+k) * binP l k / binP n k / (n+1+k:ℂ)
private noncomputable def ratQ (n j l : ℕ) : ℂ :=
  ∑ k ∈ range (n+1), binP j k * ratW n l k

private lemma weight_step (n l k : ℕ) (hk : k < n) :
    ((k+1:ℂ)^2-(n+1:ℂ)^2) * ratW n l (k+1) = (lam l - lam k) * ratW n l k := by
  have hb := binP_nonzero n k hk.le
  have hB := binP_nonzero n (k+1) hk
  have hd : (n+1+k:ℂ) ≠ 0 := by exact_mod_cast (show n+1+k ≠ 0 by omega)
  have he : (n+1+(k+1):ℂ) ≠ 0 := by exact_mod_cast (show n+1+(k+1) ≠ 0 by omega)
  unfold ratW
  rw [show n+l+(k+1) = n+l+k+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  have hs := binP_succ n k
  have ht := binP_succ l k
  unfold lam at *
  linear_combination (norm := ring) (-1:ℂ)^(n+l+k) * (n+k+2:ℂ) *
    (binP n (k+1) * ht - binP l (k+1) * hs)

private lemma ratQ_rec (n j l : ℕ) (hj : j < n) :
    2*dimJ j * lam l * ratQ n j l =
      mid n j * ratQ n j l - dn n j * ratQ n (j-1) l - up n j * ratQ n (j+1) l := by
  let B := fun k => mid n j * binP j k - dn n j * binP (j-1) k - up n j * binP (j+1) k -
    2*dimJ j * lam l * binP j k
  let H := fun k => 2*dimJ j * (lam l - lam k) * binP j k * ratW n l k
  have bz : B 0 * ratW n l 0 = -H 0 := by
    simp [B,H,binP,mid,dn,up,sc,dimJ,lam]
    ring
  have hs (k : ℕ) (hk : k < n) : B (k+1) * ratW n l (k+1) = H k - H (k+1) := by
    dsimp only [B,H]
    rw [bin_root]
    linear_combination (2*dimJ j * binP j k) * weight_step n l k hk
  have hz : (∑ k ∈ range (n+1), B k * ratW n l k) = 0 := by
    rw [sum_range_succ',bz]
    have hx : (∑ k ∈ range n, B (k+1) * ratW n l (k+1)) =
        ∑ k ∈ range n, (H k - H (k+1)) := sum_congr rfl fun k hk => hs k (mem_range.mp hk)
    have hh : H n = 0 := by simp [H,binP,Nat.choose_eq_zero_of_lt hj]
    rw [hx,sum_range_sub',hh]; ring
  apply Eq.symm
  apply sub_eq_zero.mp
  unfold ratQ
  simp only [mul_sum, ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) hz
  dsimp only [B]
  ring

private noncomputable def ratS (n j l : ℕ) : ℂ := (-1:ℂ)^j * ratQ n j l

private lemma ratS_zero (n l : ℕ) : ratS n 0 l = (-1:ℂ)^(n+l) / (n+1:ℂ) := by
  unfold ratS ratQ
  rw [sum_eq_single 0]
  · simp [binP,ratW]
  · intro k _ hk
    simp [binP,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  · simp

private lemma ratS_rec (n j l : ℕ) (hj : j < n) :
    2*dimJ j * lam l * ratS n j l =
      dn n j * ratS n (j-1) l + mid n j * ratS n j l + up n j * ratS n (j+1) l := by
  have he : dn n j * ratS n (j-1) l =
      -((-1:ℂ)^j) * (dn n j * ratQ n (j-1) l) := by
    cases j with
    | zero => simp [dn]
    | succ j => rw [Nat.add_sub_cancel,ratS,pow_succ]; ring
  rw [he]
  simp only [ratS,pow_succ]
  linear_combination (-1:ℂ)^j * ratQ_rec n j l hj

private lemma upper_ne (n j : ℕ) (hj : j < n) : up n j ≠ 0 := by
  rw [up, sq_sub_sq]
  refine mul_ne_zero (by exact_mod_cast (show j+1 ≠ 0 by omega)) (mul_ne_zero ?_ ?_)
  · exact_mod_cast (show n+1+(j+1) ≠ 0 by omega)
  · exact sub_ne_zero.mpr (by exact_mod_cast (show n+1 ≠ j+1 by omega))

private lemma dot_unit {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : Matrix κ ι ℂ) (hU : Uᴴ * U = 1) (x y : ι → ℂ) :
    dotProduct (star (U *ᵥ x)) (U *ᵥ y) = dotProduct (star x) y := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]

private lemma unit_trans {n : ℕ} (U : Mat n) (hU : Uᴴ * U = 1) (x : Vn n → ℂ) (hx : IsUnitVec x) :
    IsUnitVec (U *ᵥ x) := by
  have he := congrArg Matrix.trace (rho_cov x U)
  rw [Matrix.trace_mul_cycle,hU,Matrix.one_mul,rho_trace,rho_trace] at he
  exact (Complex.ofReal_injective he).symm.trans hx

private lemma F_transport {n : ℕ} (μ : Measure SU2)
    (D : SU2 →* Matrix.unitaryGroup (Vn n) ℂ) (U : Mat n)
    (hu : Uᴴ * U = 1)
    (he : ∀ g : SU2, (D g : Mat n) = U * R n g * Uᴴ) (x : Vn n → ℂ) :
    F μ D (U *ᵥ x) = F μ (stdRep n) x := by
  unfold F
  apply integral_congr_ae
  filter_upwards with g
  have h : (D g : Mat n) *ᵥ (U *ᵥ x) = U *ᵥ (R n g *ᵥ x) := by
    rw [he, Matrix.mulVec_mulVec, Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [h,dot_unit U hu]
  rfl

private lemma F_rotate {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (h : SU2) (x : Vn n → ℂ) :
    F μ (stdRep n) (R n h *ᵥ x) = F μ (stdRep n) x := by
  have : IsTopologicalGroup SU2 := su2_isTopologicalGroup
  let f := fun (g : SU2) => ‖dotProduct (star x) (R n g *ᵥ x)‖ ^ 4
  have hp (g : SU2) : ‖dotProduct (star (R n h *ᵥ x)) (R n g *ᵥ (R n h *ᵥ x))‖ ^ 4 =
      f (h⁻¹*g*h) := by
    unfold f
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      R_mul,R_mul,R_inv,Matrix.mul_assoc]
  change (∫ g, ‖dotProduct (star (R n h *ᵥ x)) (R n g *ᵥ (R n h *ᵥ x))‖ ^ 4 ∂μ) =
    ∫ g, f g ∂μ
  simp_rw [hp]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  calc (∫ g, (f (h⁻¹*g*h) : ℂ) ∂μ) = ∫ g, (f (g*h) : ℂ) ∂μ :=
          integral_mul_left_eq_self (fun g => (f (g*h) : ℂ)) h⁻¹
    _ = _ := haar_integral_mul_right μ (fun g => (f g : ℂ)) h

private lemma R_corner (n : ℕ) (g : SU2) :
    R n g 0 0 = ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)^n := by
  have he : Pi.single (0 : Vn n) (1:ℂ) = cohVec n ![1,0] := by
    ext k
    by_cases h : k = 0
    · subst k; simp [cohVec]
    · simp [cohVec,Pi.single_eq_of_ne h,zero_pow (show k.val ≠ 0 from fun hz => h (Fin.ext hz))]
  calc R n g 0 0 = (R n g *ᵥ Pi.single 0 (1:ℂ)) 0 := by simp
    _ = _ := by
      rw [he,R,stdMat_mulVec_cohVec]
      simp [cohVec,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private lemma coherent_moment (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (n : ℕ) (h : SU2) :
    F μ (stdRep n) (R n h *ᵥ Pi.single 0 1) = 1/(2*(n:ℝ)+1) := by
  rw [F_rotate]
  have hs : (∫ g, R (2*n) g 0 0 * star (R (2*n) g 0 0) ∂μ) =
      1 / ((2*n+1 : ℕ) : ℂ) := by
    have h0 := schur_matrix_entries_same μ (stdRep (2*n)) (stdMat_continuous (2*n))
      (stdRep_isIrreducible (2*n)) 0 0 0 0
    rw [if_pos ⟨rfl,rfl⟩] at h0
    exact h0
  apply Complex.ofReal_injective
  unfold F
  rw [← integral_complex_ofReal]
  refine Eq.trans ?_ (hs.trans (by push_cast; rfl))
  apply integral_congr_ae
  filter_upwards with g
  change ((‖dotProduct (star (Pi.single (0:Vn n) (1:ℂ))) (R n g *ᵥ Pi.single 0 1)‖ ^ 4 : ℝ) : ℂ) = _
  have hh : dotProduct (star (Pi.single (0:Vn n) (1:ℂ))) (R n g *ᵥ Pi.single 0 1) =
      R n g 0 0 := by simp [dotProduct,Pi.single_apply]
  rw [hh,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    R_corner,R_corner,mul_comm 2 n,pow_mul]
  simp only [norm_pow]
  push_cast
  ring

private lemma coef_eval {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (s : SplitRep n) (l : ℕ) (hl : l ≤ n) (j : ℕ) (hj : j ≤ n) :
    coef s l j = dimJ l * ratS n j l := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [coef_start μ s l hl, ratS_zero]
    | succ k =>
      have hkn : k < n := hj
      have h1 := coef_rec μ s l k hkn
      rw [ih k (by omega) (by omega),ih (k-1) (by omega) (by omega)] at h1
      apply mul_left_cancel₀ (upper_ne n k hkn)
      linear_combination dimJ l * ratS_rec n k l hkn - h1

private noncomputable def realS (n j l : ℕ) : ℝ :=
  let c := fun r k : ℕ => (r.choose k : ℝ) * (r+k).choose k
  ∑ k ∈ range (n+1), (-1:ℝ)^(n+j+l+k) * c j k * c l k / c n k / (n+1+k:ℝ)

private lemma realS_cast (n j l : ℕ) : (realS n j l : ℂ) = ratS n l j := by
  unfold realS ratS ratQ
  rw [Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [ratW,binP,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast]
  rw [show n+j+l+k = l+(n+j+k) by omega,pow_add]
  ring

private lemma crossing_formula {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (s : SplitRep n) (j : ℕ) (hj : j ≤ n) :
    crossM n (proj s j) =
      ∑ l ∈ range (n+1), (dimJ j * (realS n j l : ℂ)) • proj s l := by
  rw [expand_comm s _ (cross_comm s j)]
  refine sum_congr rfl fun l hl => ?_
  rw [realS_cast, ← coef_eval μ s j hj l (Nat.le_of_lt_succ (mem_range.mp hl))]
  rfl

private noncomputable def mass {n : ℕ} (s : SplitRep n) (X : Big n) (j : ℕ) : ℝ :=
  (proj s j * X).trace.re

private lemma mass_sum {n : ℕ} (s : SplitRep n) (X : Big n) (hx : X.trace = 1) :
    (∑ j ∈ range (n+1), mass s X j) = 1 := by
  unfold mass
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,proj_sum,Matrix.one_mul,hx,Complex.one_re]

private lemma mass_real {n : ℕ} (s : SplitRep n) (v w : Vn n → ℂ) (j : ℕ) :
    0 ≤ mass s (rho v ⊗ₖ rho w) j ∧
    (mass s (rho v ⊗ₖ rho w) j : ℂ) = (proj s j * (rho v ⊗ₖ rho w)).trace := by
  let z : TT n → ℂ := fun p => v p.1 * w p.2
  have he : rho v ⊗ₖ rho w = rho z := by
    ext ⟨i,k⟩ ⟨r,t⟩
    simp only [rho,z,Matrix.kronecker_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_mul']
    ring
  have ht : (proj s j * (rho v ⊗ₖ rho w)).trace =
      ((∑ i, ‖((s.v j)ᴴ *ᵥ z) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [he,proj,Matrix.trace_mul_cycle,Matrix.trace_mul_cycle,
      ← rho_trace,← rho_cov z (s.v j)ᴴ, Matrix.conjTranspose_conjTranspose]
  unfold mass
  rw [ht,Complex.ofReal_re]
  exact ⟨sum_nonneg fun i _ => sq_nonneg _,rfl⟩

private lemma mass_cross {n : ℕ} (s : SplitRep n) (ψ : Vn n → ℂ) :
    let X : Big n := rho ψ ⊗ₖ rho ψ
    ∀ j, 0 ≤ mass s (crossM n X) j ∧ (mass s (crossM n X) j : ℂ) =
      (proj s j * crossM n X).trace := by
  intro X j
  have he : (rho ψ)ᵀ = rho (star ψ) := by
    ext a b
    simp [rho,Matrix.vecMulVec_apply,mul_comm]
  have he' : crossM n X = rho ψ ⊗ₖ rho (R n weylJ *ᵥ star ψ) := by
    unfold X
    rw [cross_k,revB,he,rho_cov]
  rw [he']
  exact mass_real s _ _ j

private lemma spin_moment_data {n : ℕ} (μ : Measure SU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (s : SplitRep n)
    (ψ : Vn n → ℂ) (hψ : IsUnitVec ψ) :
    ∃ a q : ℕ → ℝ,
      (∀ j ≤ n, 0 ≤ a j) ∧ (∀ l ≤ n, 0 ≤ q l) ∧
      (∑ j ∈ range (n+1), (2*(j : ℝ)+1) * a j) = 1 ∧
      (∑ l ∈ range (n+1), q l) = 1 ∧
      (∀ j ≤ n, a j = ∑ l ∈ range (n+1), realS n j l * q l) ∧
      F μ (stdRep n) ψ = ∑ j ∈ range (n+1), (2*(j : ℝ)+1) * (a j)^2 := by
  let X : Big n := rho ψ ⊗ₖ rho ψ
  let a := fun j => mass s X j / (2*(j:ℝ)+1)
  let q := mass s (crossM n X)
  have hx : X.trace = 1 := by
    unfold X
    rw [Matrix.trace_kronecker,rho_trace,show ∑ i, ‖ψ i‖ ^ 2 = 1 from hψ]
    simp
  have hy : (crossM n X).trace = 1 := by
    have ho : crossM n (1 : Big n) = 1 := by
      rw [← Matrix.one_kronecker_one (m := Vn n) (n := Vn n),cross_k,revB_one]
    have he := cross_isom X (1:Big n)
    rwa [ho,Matrix.mul_one,Matrix.mul_one,hx] at he
  have ha (j : ℕ) : (a j : ℂ) = (proj s j * X).trace / dimJ j := by
    unfold a
    rw [Complex.ofReal_div,(mass_real s ψ ψ j).2,dimJ]
    push_cast
    rfl
  have hq (l : ℕ) : (q l : ℂ) = (proj s l * crossM n X).trace := (mass_cross s ψ l).2
  refine ⟨a,q,fun j _ => div_nonneg (mass_real s ψ ψ j).1 (by positivity),
    fun j _ => (mass_cross s ψ j).1,?_,mass_sum s _ hy,?_,?_⟩
  · refine Eq.trans (sum_congr rfl fun j _ => ?_) (mass_sum s X hx)
    exact mul_div_cancel₀ (mass s X j) (by positivity)
  · intro j hj
    apply Complex.ofReal_injective
    rw [ha,Complex.ofReal_sum,div_eq_iff (dim_ne j),← cross_isom (proj s j) X,
      crossing_formula μ s j hj,Matrix.sum_mul,Matrix.trace_sum,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.ofReal_mul,hq]
    ring
  · apply Complex.ofReal_injective
    rw [F_data μ s,Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_pow,ha,show ((2*(j:ℝ)+1 : ℝ) : ℂ) = dimJ j by
      simp [dimJ]]
    change (proj s j * X).trace / dimJ j * (proj s j * X).trace = _
    field_simp [dim_ne j]

private theorem proof_R1_H3 : R1_H3 := by
  unfold R1_H3
  intro c u S d hd μ _ _ D hD hi
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨U,hU,hU',hEq⟩ := irrep_unitarily_equiv_stdRep μ D hD hi
    obtain ⟨s⟩ := tensor_decomposition μ n
    let e : Vn n → ℂ := Pi.single 0 1
    have hu : IsUnitVec e := (stdRep_highestWeight n).1
    have ha (g : SU2) : (D g : Mat n) *ᵥ (U *ᵥ e) = U *ᵥ (R n g *ᵥ e) := by
      rw [hEq, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.mulVec_mulVec]
    refine ⟨U *ᵥ e,unit_trans U hU e hu,?_,?_,?_⟩
    · intro g θ hg
      rw [ha]
      have hw : R n g *ᵥ e = _ := (stdRep_highestWeight n).2 g θ hg
      rw [hw,Matrix.mulVec_smul]
    · intro g
      rw [ha,F_transport μ D U hU hEq]
      exact coherent_moment μ n g
    · intro ψ hψ
      have hψ' := unit_trans Uᴴ (by rw [Matrix.conjTranspose_conjTranspose,hU']) ψ hψ
      have hF := F_transport μ D U hU hEq (Uᴴ *ᵥ ψ)
      rw [Matrix.mulVec_mulVec,hU',Matrix.one_mulVec] at hF
      rw [hF]
      exact spin_moment_data μ s _ hψ'

end OMA.Proof_mo_168131

open OMA.S_mo_168131
theorem OMA.solution : type_of% @OMA.S_mo_168131.main := by
  have hA := OMA.Proof_mo_168131.H4R1H4R1_main
    OMA.Proof_mo_168131.proof_H4R1H4R1_H1
    OMA.Proof_mo_168131.proof_H4R1H4R1_H2
    OMA.Proof_mo_168131.proof_H4R1H4R1_H3
  have hS := OMA.Proof_mo_168131.H4R1_main
    OMA.Proof_mo_168131.proof_H4R1_H1
    OMA.Proof_mo_168131.proof_H4R1_H2
    OMA.Proof_mo_168131.proof_H4R1_H3 hA
  exact OMA.Proof_mo_168131.R1_main
    OMA.Proof_mo_168131.proof_R1_H1
    OMA.Proof_mo_168131.proof_R1_H2
    OMA.Proof_mo_168131.proof_R1_H3 hS
