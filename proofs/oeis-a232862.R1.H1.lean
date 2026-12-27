import OMAReductions.R_oeis_a232862_R1

-- Step H1 of reduction oeis-a232862.R1 (reductions/oeis-a232862.R1.lean)
-- Credit: @julianibarz

private def primePrefix (b : ℕ) : List ℕ :=
  (List.range b).filter (fun p => decide p.Prime)

private theorem primePrefix_getElem (b i : ℕ) (hi : i < (primePrefix b).length) :
    Nat.nth Nat.Prime i = (primePrefix b)[i] := by
  let ps := primePrefix b
  let p := ps[i]
  have hp_mem : p ∈ ps := List.getElem_mem hi
  have hmem (q : ℕ) : q ∈ ps ↔ q < b ∧ q.Prime := by
    simp [ps, primePrefix]
  have hp := (hmem p).mp hp_mem
  have hlt := List.pairwise_iff_getElem.mp
    ((List.pairwise_lt_range (n := b)).filter (fun q => decide q.Prime))
  let pre := ps.take i
  have hpre : (Finset.range p).filter Nat.Prime = pre.toFinset := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, pre,
      List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hqp, hq⟩
      have hqb := hqp.trans hp.1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp ((hmem q).mpr ⟨hqb, hq⟩)
      have hji : j < i := by
        rcases lt_trichotomy j i with h | rfl | h
        · exact h
        · exact (hqp.ne heq.symm).elim
        · have hpq : p < q := heq ▸ hlt i j hi hj h
          exact (hqp.asymm hpq).elim
      exact ⟨j, lt_min hji hj, heq⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' := lt_of_lt_of_le hj (min_le_right _ _)
      exact ⟨hlt j i hj' hi (lt_of_lt_of_le hj (min_le_left _ _)),
        ((hmem _).mp (List.getElem_mem hj')).2⟩
  have hn : pre.Nodup := (List.nodup_range.filter _).sublist (List.take_sublist i ps)
  have hc : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range, hpre, List.toFinset_card_of_nodup hn]
    exact List.length_take.trans (min_eq_left (Nat.le_of_lt hi))
  calc
    Nat.nth Nat.Prime i = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := congrArg _ hc.symm
    _ = p := Nat.nth_count hp.2

-- For a composite number in this range, its least prime factor is at most 47.
private def primeTest (p : ℕ) : Bool :=
  if p ≤ 47 then decide p.Prime else p.gcd 258623241511168180642964355153611979969197632389120000000000 == 1

private theorem primeTest_spec {p : ℕ} (hp : p < 2252) :
    primeTest p = true ↔ p.Prime := by
  unfold primeTest
  split_ifs with hsmall
  · simp
  · have hfac : Nat.factorial 47 = 258623241511168180642964355153611979969197632389120000000000 := by rfl
    rw [← hfac, beq_iff_eq]
    constructor
    · intro hg
      by_contra hnp
      have hf := Nat.minFac_prime (n := p) (by omega)
      have hs := Nat.minFac_sq_le_self (n := p) (by omega) hnp
      have hb : p.minFac ≤ 47 := by
        by_contra! h
        have hm := Nat.mul_le_mul h h
        rw [pow_two] at hs
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hb)
      rw [hg] at hd
      exact hf.not_dvd_one hd
    · intro h
      exact h.coprime_factorial_of_lt (by omega)

private def primes : List ℕ := (List.range 2252).filter primeTest

private theorem primes_correct : primePrefix 2252 = primes := by
  unfold primePrefix primes
  apply List.filter_congr
  intro p hp
  exact Bool.eq_iff_iff.mpr (by simpa using (primeTest_spec (List.mem_range.mp hp)).symm)

private def residue (n : ℕ) (pi : ℕ × ℕ) : ℕ :=
  (pi.1 - (pi.2 + 1)) % n

private def residueMask (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pi :: rest => 2 ^ residue n pi ||| residueMask n rest

private theorem residueMask_spec (n r : ℕ) (ps : List (ℕ × ℕ)) :
    (residueMask n ps).testBit r = true ↔ ∃ pi ∈ ps, residue n pi = r := by
  induction ps with
  | nil => simp [residueMask]
  | cons p ps ih => simp [residueMask, Nat.testBit_or, Nat.testBit_two_pow, ih]

private def covers (n : ℕ) (ps : List ℕ) : Bool :=
  let mask := residueMask n (ps.take ((n ^ 2 + 6) / 2)).zipIdx
  mask == 2 ^ n - 1

private theorem covers_correct {n r : ℕ} {ps : List ℕ} (hr : r < n)
    (h : covers n ps = true) :
    ∃ pi ∈ (ps.take ((n ^ 2 + 6) / 2)).zipIdx, residue n pi = r := by
  have eq : residueMask n (ps.take ((n ^ 2 + 6) / 2)).zipIdx = 2 ^ n - 1 :=
    beq_iff_eq.mp h
  apply (residueMask_spec _ _ _).mp
  rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true hr]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
private theorem covers_all : (List.range' 1 60).all (fun n => covers n primes) = true := by
  rfl

private theorem solutionOfCoverage (ps : List ℕ) (hprimes : primePrefix 2252 = ps)
    (hcoverage : (List.range' 1 60).all (fun n => covers n ps) = true) :
    OMA.R_oeis_a232862_R1.H1 := by
  intro n hn hn60 r hr
  have hm : n ∈ List.range' 1 60 :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hcover := List.all_eq_true.mp hcoverage n hm
  obtain ⟨⟨p, i⟩, hmem, hresidue⟩ := covers_correct hr hcover
  obtain ⟨_, hi, hp⟩ := List.mem_zipIdx hmem
  simp only [Nat.zero_add, Nat.sub_zero] at hi hp
  rw [List.length_take] at hi
  have hi' := lt_of_lt_of_le hi (min_le_right _ _)
  have hbound := lt_of_lt_of_le hi (min_le_left _ _)
  have hnth : Nat.nth Nat.Prime i = ps[i]'hi' := by
    have h := primePrefix_getElem 2252 i
    rw [hprimes] at h
    exact h hi'
  have hprime : Nat.nth Nat.Prime i = p := by
    rw [hnth]
    simpa only [List.getElem_take] using hp.symm
  refine ⟨i + 1, by omega, by omega, ?_⟩
  simpa only [residue, Nat.add_sub_cancel, hprime] using hresidue




theorem OMA.solution : OMA.R_oeis_a232862_R1.H1 :=
  solutionOfCoverage primes primes_correct covers_all
