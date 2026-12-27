import OMAReductions.R_OeisA238902_conjecture_2_R1_H2_R2

-- Credit: @damred
-- A unit of symbol -1 cancels each full period. For the last prefix,
-- sum 2 * 1_{a < r} * J(a) ≤ 1_{(a,N) = 1} + J(a) over all residues.
open Finset

private theorem same_symbol {a b N : ℕ} (h : a ≡ b [MOD N]) :
    jacobiSym (a : ℤ) N = jacobiSym (b : ℤ) N := by
  apply jacobiSym.mod_left'
  change a % N = b % N at h
  exact_mod_cast h

private theorem odd_exp (m : ℕ) (h : ¬ m.IsTriangular) :
    ∃ p ∈ (8*m+1).primeFactors, Odd ((8*m+1).factorization p) := by
  let N := 8*m+1
  by_contra hn
  have he (p : ℕ) (hp : p ∈ N.primeFactors) :
      2 * (N.factorization p / 2) = N.factorization p := by
    rcases Nat.even_or_odd (N.factorization p) with he | ho
    · obtain ⟨k,hk⟩ := he
      omega
    · exact (hn ⟨p,hp,ho⟩).elim
  let x := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)
  have hx : x^2 = N := by
    unfold x
    rw [← Finset.prod_pow]
    refine Eq.trans (Finset.prod_congr rfl ?_) (Nat.prod_primeFactors_pow_factorization
      (show N ≠ 0 by unfold N; omega)).symm
    intro p hp
    rw [← pow_mul, Nat.mul_comm _ 2, he p hp]
  change x^2 = 8*m+1 at hx
  rcases Nat.even_or_odd x with he | ho
  · obtain ⟨k,hk⟩ := he
    rw [hk, show (k+k)^2 = 4*k^2 by ring] at hx
    omega
  · obtain ⟨j,hj⟩ := ho
    have hu : 2*m = j*(j+1) := by nlinarith [hx, congrArg (fun z : ℕ => z^2) hj]
    exact h ⟨j, by unfold Nat.triangular; omega⟩

private theorem negative_unit (m : ℕ) (h : ¬ m.IsTriangular) :
    ∃ u : ℕ, jacobiSym (u : ℤ) (8*m+1) = -1 := by
  let N := 8*m+1
  have hn : N ≠ 0 := by unfold N; omega
  obtain ⟨p,hp,ho⟩ := odd_exp m h
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  haveI : Fact p.Prime := ⟨hp'⟩
  have h2 : p ≠ 2 := by intro he; rw [he] at hd; omega
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by simpa only [ZMod.ringChar_zmod_n] using h2)
  have hz' : jacobiSym (z.val : ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using hz
  obtain ⟨u,hup,huc⟩ := Nat.chineseRemainder (Nat.coprime_ordCompl hp' hn) z.val 1
  refine ⟨u, ?_⟩
  change jacobiSym (u : ℤ) N = -1
  calc
    _ = jacobiSym (u : ℤ) (ordProj[p] N * ordCompl[p] N) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
    _ = -1 := by
      rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp'.ne_zero) (Nat.ordCompl_pos p hn).ne',
        jacobiSym.pow_right, same_symbol hup, hz', same_symbol huc, Nat.cast_one,
        jacobiSym.one_left, mul_one]
      exact ho.neg_one_pow

private theorem period_sum (N u : ℕ) (hn : 0 < N)
    (hu : jacobiSym (u : ℤ) N = -1) :
    (∑ a ∈ range N, jacobiSym (a : ℤ) N) = 0 := by
  let f (a : ℕ) := (u*a) % N
  have hc : N.Coprime u := by
    apply Nat.coprime_comm.mp
    have hg : (u : ℤ).gcd (N : ℤ) = 1 := by
      by_contra h
      have hz := (jacobiSym.eq_zero_iff (a := (u : ℤ)) (b := N)).mpr ⟨hn.ne',h⟩
      omega
    simpa [Nat.Coprime, Int.gcd] using hg
  have hi : Set.InjOn f (↑(range N) : Set ℕ) := by
    intro a ha b hb he
    have h : u*a ≡ u*b [MOD N] := he
    exact (h.cancel_left_of_coprime hc).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have he : (range N).image f = range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ hn)
    · exact (Finset.card_image_of_injOn hi).ge
  have hs : (∑ a ∈ range N, jacobiSym (a : ℤ) N) =
      -(∑ a ∈ range N, jacobiSym (a : ℤ) N) := by
    calc
      _ = ∑ a ∈ (range N).image f, jacobiSym (a : ℤ) N := by rw [he]
      _ = ∑ a ∈ range N, jacobiSym (f a : ℤ) N := Finset.sum_image hi
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro a _
        have hm : f a ≡ u*a [MOD N] := Nat.mod_mod _ _
        rw [same_symbol hm, Nat.cast_mul, jacobiSym.mul_left, hu, neg_one_mul]
  omega

private theorem initial_sum (N r : ℕ) (hn : 0 < N) (hr : r ≤ N)
    (hzero : (∑ a ∈ range N, jacobiSym (a : ℤ) N) = 0) :
    2 * (∑ a ∈ range r, jacobiSym (a : ℤ) N) ≤ (N.totient : ℤ) := by
  have hset : (range N).filter (fun a => a < r) = range r := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  have count : (∑ a ∈ range N, if N.Coprime a then (1:ℤ) else 0) = (N.totient : ℤ) := by
    rw [← Finset.sum_filter]
    simp [Nat.totient]
  rw [← hset, Finset.sum_filter, ← count]
  conv_rhs => rw [← add_zero (∑ a ∈ range N, if N.Coprime a then (1:ℤ) else 0), ← hzero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases hc : N.Coprime a
  · rw [if_pos hc]
    rcases jacobiSym.trichotomy (a : ℤ) N with ha | ha | ha <;>
      rw [ha] <;> split <;> omega
  · have hg : (a : ℤ).gcd (N : ℤ) ≠ 1 := by
      simpa [Int.gcd, Nat.Coprime] using (mt Nat.coprime_comm.mp hc : ¬ a.Coprime N)
    have hz := (jacobiSym.eq_zero_iff (a := (a : ℤ)) (b := N)).mpr ⟨hn.ne',hg⟩
    rw [if_neg hc, hz]
    split <;> omega

theorem OMA.solution : OMA.R_OeisA238902_conjecture_2_R1_H2_R2.H1 := by
  intro m M h
  let N := 8*m+1
  have hn : 0 < N := by unfold N; omega
  obtain ⟨u,hu⟩ := negative_unit m h
  have hz := period_sum N u hn hu
  change 2 * (∑ a ∈ range M, jacobiSym (a : ℤ) N) ≤ (N.totient : ℤ)
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM : M ≤ N
    · exact initial_sum N M hn hM hz
    have hs : (∑ a ∈ range M, jacobiSym (a : ℤ) N) =
        ∑ a ∈ range (M-N), jacobiSym (a : ℤ) N := by
      conv_lhs => rw [show M = N + (M-N) by omega, Finset.sum_range_add, hz, zero_add]
      apply Finset.sum_congr rfl
      intro a _
      exact same_symbol (by change (N+a) % N = a % N; simp)
    rw [hs]
    exact ih (M-N) (by omega)
