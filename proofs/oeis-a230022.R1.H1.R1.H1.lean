import OMAReductions.R_oeis_a230022_R1_H1_R1

-- Step oeis-a230022.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a230022.R1.H1.R1
-- Credit: @amp2600
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 80 →     ∃ s : Finset ℕ, s ⊆ range n ∧ n-1 ≤ s.card^2 ∧       Set.InjOn (fun k => Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)) s

open Finset

private def bases : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

private theorem enough :
    ∀ i : Fin 81, 2 ≤ i.val → ∃ q ∈ bases, q ∣ i.val := by decide +kernel

private def trial (p : ℕ) : Bool :=
  if p > 6400 then decide p.Prime
  else decide (2 ≤ p) && bases.all (fun d => (p % d != 0) || (p == d))

private theorem trial_spec (p : ℕ) : trial p = true ↔ p.Prime := by
  unfold trial
  split
  · exact decide_eq_true_iff
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨hp, f⟩
      apply Nat.prime_def_le_sqrt.mpr
      refine ⟨hp, ?_⟩
      intro m hm hq hd
      have m2 := Nat.le_sqrt.mp hq
      have ml : m < 81 := by nlinarith
      obtain ⟨q, hq, hqm⟩ := enough ⟨m, ml⟩ hm
      have hz := Nat.mod_eq_zero_of_dvd (dvd_trans hqm hd)
      have : p = q := (f q hq).resolve_left (by omega)
      have small : q ≤ m := Nat.le_of_dvd (by omega) hqm
      nlinarith
    · intro hp
      refine ⟨hp.two_le, ?_⟩
      intro d hd
      by_cases he : p%d = 0
      · have h2 : ∀ q ∈ bases, 2 ≤ q := by decide
        have := h2 d hd
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h1|h1
        · omega
        · exact Or.inr h1.symm
      exact Or.inl he

-- Evaluate each selected interval locally, without counting its prefix.
private noncomputable def blockSum (a : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i r => r + if trial (a + (i+1)) then 1 else 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem blockSum_add (a m : ℕ) :
    Nat.primeCounting (a+m) = Nat.primeCounting a + blockSum a m := by
  induction m with
  | zero => exact (Nat.add_zero _).symm
  | succ i ih =>
    change Nat.count Nat.Prime (a+i+1+1) = _
    rw [Nat.count_succ]
    change Nat.primeCounting (a+i) + _ = _
    rw [ih, add_assoc]
    change _ + (_ + _) = _ + (blockSum a i + if trial (a+i+1) then 1 else 0)
    simp only [trial_spec]

private noncomputable def score (n k : ℕ) := blockSum (k*n) n

private theorem score_eq (n k : ℕ) :
    Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n) = score n k := by
  rw [Nat.succ_mul, blockSum_add, Nat.add_sub_cancel_left]
  rfl

private def reps : List (List ℕ) :=
  [[],
   [],
   [0],
   [0, 1],
   [0, 2],
   [0, 1],
   [0, 1, 4],
   [0, 1, 3],
   [0, 1, 2],
   [0, 1, 2],
   [0, 2, 4],
   [0, 1, 4, 9],
   [0, 1, 2, 5],
   [0, 1, 9, 11],
   [0, 1, 2, 6],
   [0, 1, 3, 8],
   [0, 1, 2, 3],
   [0, 1, 5, 7],
   [0, 1, 2, 6, 8],
   [0, 1, 3, 4, 5],
   [0, 1, 2, 4, 10],
   [0, 1, 4, 5, 15],
   [0, 1, 2, 3, 5],
   [0, 1, 4, 5, 6],
   [0, 1, 2, 3, 12],
   [0, 1, 3, 4, 8],
   [0, 1, 4, 5, 11],
   [0, 1, 2, 4, 5, 19],
   [0, 1, 3, 4, 7, 18],
   [0, 1, 2, 4, 8, 11],
   [0, 1, 3, 4, 10, 17],
   [0, 1, 2, 6, 9, 17],
   [0, 1, 2, 6, 10, 16],
   [0, 1, 4, 6, 9, 16],
   [0, 1, 2, 3, 6, 8],
   [0, 1, 3, 4, 9, 15],
   [0, 1, 2, 3, 4, 8],
   [0, 1, 2, 3, 7, 9],
   [0, 1, 3, 5, 10, 18, 35],
   [0, 1, 3, 4, 5, 10, 13],
   [0, 1, 2, 3, 4, 5, 12],
   [0, 1, 2, 5, 7, 13, 19],
   [0, 1, 2, 3, 5, 7, 12],
   [0, 1, 2, 6, 7, 12, 18],
   [0, 1, 3, 4, 12, 25, 28],
   [0, 1, 2, 3, 4, 11, 15],
   [0, 1, 2, 4, 7, 11, 15],
   [0, 1, 2, 3, 6, 14, 19],
   [0, 1, 2, 6, 8, 22, 23],
   [0, 1, 2, 6, 8, 15, 23],
   [0, 1, 3, 4, 5, 6, 10],
   [0, 1, 2, 4, 6, 10, 13, 18],
   [0, 1, 2, 3, 6, 8, 9, 13],
   [0, 1, 2, 4, 6, 9, 18, 25],
   [0, 1, 2, 3, 6, 9, 16, 25],
   [0, 1, 2, 4, 5, 6, 9, 21],
   [0, 1, 2, 3, 4, 5, 9, 16],
   [0, 1, 2, 3, 4, 5, 13, 23],
   [0, 1, 2, 4, 5, 10, 15, 21],
   [0, 1, 2, 3, 5, 8, 15, 19],
   [0, 1, 2, 4, 6, 8, 11, 22],
   [0, 1, 3, 4, 5, 8, 18, 22],
   [0, 1, 3, 4, 8, 10, 12, 21],
   [0, 1, 4, 5, 8, 11, 21, 41],
   [0, 1, 2, 3, 5, 8, 11, 21],
   [0, 1, 3, 6, 8, 9, 17, 21],
   [0, 1, 2, 3, 4, 6, 8, 10, 20],
   [0, 1, 2, 3, 4, 5, 7, 10, 20],
   [0, 1, 2, 3, 4, 5, 7, 13, 19],
   [0, 1, 2, 3, 4, 7, 13, 15, 19],
   [0, 1, 2, 3, 4, 7, 11, 16, 19],
   [0, 1, 2, 4, 5, 6, 7, 16, 19],
   [0, 1, 2, 4, 7, 9, 11, 12, 30],
   [0, 1, 3, 4, 5, 7, 9, 18, 29],
   [0, 1, 3, 4, 7, 8, 12, 13, 18],
   [0, 1, 2, 4, 7, 10, 15, 16, 18],
   [0, 1, 2, 5, 9, 10, 15, 25, 35],
   [0, 1, 2, 3, 6, 9, 13, 17, 21],
   [0, 1, 3, 5, 6, 8, 9, 11, 17],
   [0, 1, 2, 4, 6, 9, 13, 14, 17],
   [0, 1, 3, 4, 6, 7, 9, 14, 22]]

private noncomputable def good (n : ℕ) : Bool :=
  let l := reps[n]?.getD []
  l.all (· < n) && decide (n-1 ≤ l.length^2) && decide ((l.map (score n)).Nodup)

private noncomputable def batch (j : ℕ) : Bool :=
  (List.range 5).all fun i => good (5*j+i+1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b0 : batch 0 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b1 : batch 1 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b2 : batch 2 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b3 : batch 3 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b4 : batch 4 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b5 : batch 5 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b6 : batch 6 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b7 : batch 7 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b8 : batch 8 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b9 : batch 9 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b10 : batch 10 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b11 : batch 11 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b12 : batch 12 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b13 : batch 13 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b14 : batch 14 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem b15 : batch 15 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem batches (i : Fin 16) : batch i.val = true := by
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15

theorem OMA.solution : OMA.R_oeis_a230022_R1_H1_R1.H1 := by
  intro n hn0 hn
  let j : Fin 16 := ⟨(n-1)/5, by omega⟩
  have h := List.all_eq_true.mp (batches j) ((n-1)%5) (List.mem_range.mpr (by omega))
  have hn' : 5*j.val + (n-1)%5 + 1 = n := by dsimp [j]; omega
  change good (5*j.val + (n-1)%5 + 1) = true at h
  rw [hn'] at h
  have ok : good n = true := h
  let l := reps[n]?.getD []
  have hs : (∀ x ∈ l, x < n) ∧ n-1 ≤ l.length^2 ∧ (l.map (score n)).Nodup := by
    simpa only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc, l] using ok
  refine ⟨l.toFinset, ?_, ?_, ?_⟩
  · exact fun k hk => mem_range.mpr (hs.1 k (List.mem_toFinset.mp hk))
  · rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ hs.2.2)]
    exact hs.2.1
  · intro i hi j hj h
    simp only [score_eq] at h
    exact List.inj_on_of_nodup_map hs.2.2 (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) h
