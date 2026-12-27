import OMAReductions.R_Green36_green_36_R3

-- Step Green36.green_36.R3.H1: hypothesis H1 of reduction Green36.green_36.R3
-- Credit: @amp2600
-- H1 := ∀ m n d : ℕ, 2 ≤ d → ∀ E : Finset (Fin m × Fin m × Fin m),     (∀ t ∈ E, t.2.1 ≠ t.2.2) →     let P := E.filter (fun t => t.1 = t.2.1 ∨ t.1 = t.2.2)     n*d^3 + P.card*d + (E \ P).card ≤ m*d^2 →     ∃ S : Finset (Fin m),       n + (E.filter (fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S)).card ≤ S.card

open Finset

private lemma greenMass {m d : ℕ} (z : Fin d) (A : Finset (Fin m)) :
    (∑ c : Fin m → Fin d, if ∀ i ∈ A, c i = z then (1:ℕ) else 0) * d^A.card =
    Fintype.card (Fin m → Fin d) := by
  classical
  let B (i : Fin m) := if i ∈ A then ({z} : Finset (Fin d)) else univ
  have eq : univ.filter (fun c : Fin m → Fin d => ∀ i ∈ A, c i = z) =
      Fintype.piFinset B := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ A
      · simp [B, hi, h i hi]
      · simp [B, hi]
    · intro h i hi
      simpa [B, hi] using h i
  have ed : d ^ A.card = ∏ i : Fin m, if i ∈ A then d else 1 := by
    rw [← prod_filter]
    simp
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, eq, Fintype.card_piFinset, ed,
    ← prod_mul_distrib]
  calc
    _ = ∏ _i : Fin m, d := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ A <;> simp [B, hi]
    _ = _ := by simp

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Green36_green_36_R3.H1 := by
  classical
  intro m n d hd E hE P hcost
  let z : Fin d := ⟨0, by omega⟩
  let : Nonempty (Fin d) := ⟨z⟩
  let T := Fintype.card (Fin m → Fin d)
  let S (c : Fin m → Fin d) := univ.filter fun i => c i = z
  let A (t : Fin m × Fin m × Fin m) : Finset (Fin m) := {t.1,t.2.1,t.2.2}
  let F (c : Fin m → Fin d) := E.filter fun t => t.1 ∈ S c ∧ t.2.1 ∈ S c ∧ t.2.2 ∈ S c
  have hs : (∑ c, (S c).card * d^3) = m*d^2*T := by
    simp only [S, Finset.card_filter, sum_mul]
    rw [sum_comm]
    have hm (i : Fin m) : (∑ c : Fin m → Fin d, (if c i = z then 1 else 0) * d^3) = d^2*T := by
      have h := greenMass z {i}
      simp only [card_singleton, pow_one, mem_singleton, forall_eq] at h
      rw [← sum_mul, show d^3 = d * d^2 by ring, ← mul_assoc, h, mul_comm]
    simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_assoc]
  have hf : (∑ c, (F c).card * d^3) = (P.card*d+(E \ P).card)*T := by
    let w (t : Fin m × Fin m × Fin m) := if t ∈ P then d else 1
    have hw (t) (ht : t ∈ E) : d^3 = d^(A t).card * w t := by
      have hn := hE t ht
      by_cases hp : t ∈ P
      · have h2 : (A t).card = 2 := by
          rcases (mem_filter.mp hp).2 with h|h <;> simp [A, h, hn, Ne.symm hn]
        simp [h2,w,hp,pow_succ]
      · have hx : ¬(t.1 = t.2.1 ∨ t.1 = t.2.2) := fun hh => hp (mem_filter.mpr ⟨ht,hh⟩)
        have h3 : (A t).card = 3 := by
          rw [show A t = insert t.1 {t.2.1,t.2.2} from rfl, card_insert_of_notMem (by simpa using hx)]
          simp [hn]
        simp [h3,w,hp]
    have hsum : (∑ t ∈ E, w t) = P.card*d + (E \ P).card := by
      simp only [w, sum_ite]
      have heq : E.filter (· ∈ P) = P := filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
      rw [heq, show E.filter (· ∉ P) = E \ P by ext; simp]
      simp
    rw [← hsum, sum_mul]
    simp only [F, Finset.card_filter, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    rw [← sum_mul, hw t ht, ← mul_assoc, mul_comm (w t)]
    have hm := greenMass z (A t)
    simp only [S, mem_filter, mem_univ, true_and]
    simp only [A, forall_mem_insert, mem_singleton, forall_eq] at hm
    rw [hm]
  by_contra! bad
  have hlt : (∑ c, (S c).card * d^3) < ∑ c, (n+(F c).card)*d^3 :=
    sum_lt_sum_of_nonempty univ_nonempty fun c _ =>
      Nat.mul_lt_mul_of_pos_right (bad (S c)) (by positivity)
  simp only [add_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hlt
  rw [hs, hf] at hlt
  change m*d^2*T < T*(n*d^3) + _ at hlt
  have hle := Nat.mul_le_mul_right T hcost
  nlinarith only [hlt,hle]
