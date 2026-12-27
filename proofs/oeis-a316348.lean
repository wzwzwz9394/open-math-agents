import OMAStatements.S_oeis_a316348

-- Credit: @MMexicann

-- Use larger primes so that both reduced powers lie below the modulus.
-- This is the two-prime construction from @PrimordialAA's proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a316348.lean#L20-L105 (via LTS Wiki)
private lemma exists_mem_S (n : ℕ) :
    ∃ k : ℕ, 1 < k ∧ ∀ m : ℕ, 2 ≤ m → m ≤ n → Nat.gcd k (m ^ k - m) = 1 := by
  obtain ⟨p, hp, pp, ep⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n ^ 3) (by decide : (3 : ℕ) ≠ 0)
      (by decide : Nat.Coprime 2 3)
  have hc : Nat.Coprime 3 (p - 1) := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    have : p % 3 = 2 := ep
    omega
  obtain ⟨q, hq, pq, eq⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n ^ p) (by have := pp.one_lt; omega : p - 1 ≠ 0) hc
  have one {r : ℕ} (hr : r.Prime) : r ≡ 1 [MOD r - 1] :=
    (Nat.modEq_of_dvd' hr.one_lt.le (dvd_refl _)).symm
  have hk : 1 < p * q := one_lt_mul_of_lt_of_le pp.one_lt pq.one_lt.le
  refine ⟨p * q, hk, fun m hm hmn => ?_⟩
  have aux {r t : ℕ} (hr : r.Prime) (ht : 1 < t) (h : n ^ t < r)
      (he : p * q ≡ t [MOD r - 1]) : r.Coprime (m ^ (p * q) - m) := by
    have hu : m < m ^ t := by simpa using Nat.pow_lt_pow_right hm ht
    have hv := (Nat.pow_le_pow_left hmn t).trans_lt h
    have u := (Nat.coprime_of_lt_prime (by omega) (hu.trans hv) hr).symm
    rw [hr.coprime_iff_not_dvd]
    intro hd
    have e : m ^ (p * q) ≡ m ^ t [MOD r] := by
      change m ^ (p * q) % r = m ^ t % r
      rw [Nat.pow_totient_mod hr.one_lt u, Nat.pow_totient_mod (k := t) hr.one_lt u,
        Nat.totient_prime hr]
      exact congrArg (fun i : ℕ => m ^ i % r) he
    have hme := Nat.modEq_of_dvd' (Nat.le_self_pow (by omega : p * q ≠ 0) m) hd
    exact hu.ne ((hme.trans e).eq_of_lt_of_lt (hu.trans hv) hv)
  exact Nat.Coprime.mul_left
    (aux pp (by decide : 1 < 3) hp (by simpa using (one pp).mul eq))
    (aux pq pp.one_lt hq (by simpa using (one pq).mul_left p))

-- Reflection argument adapted from our shortening of @schulzee's A267999 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a267999.lean#L24-L140 (via LTS Wiki)
open Finset

-- Multiply the geometric sum congruence by n to obtain a congruence modulo n³.
private lemma pair_dvd {n : ℕ} (ho : Odd n) (x : ℤ) :
    (n : ℤ) ^ 3 ∣ ((n : ℤ) - x) ^ n + x ^ n - (n : ℤ) ^ 2 * x ^ (n - 1) := by
  have e := geom_sum₂_mul (-x + n) (-x) n
  rw [add_sub_cancel_left, ho.neg_pow, sub_neg_eq_add] at e
  have h := mul_dvd_mul_right (odd_sq_dvd_geom_sum₂_sub (-x) 1 ho) (n : ℤ)
  rw [mul_one, sub_mul, e, neg_add_eq_sub, (Nat.Odd.sub_odd ho odd_one).neg_pow,
    mul_right_comm (n : ℤ), ← pow_two, ← pow_succ] at h
  exact h

private lemma cube_dvd {n b : ℕ} (hn : 1 < n) (hb : 0 < b) (ho : Odd n)
    (u : b.Coprime n) (v : (b ^ (n - 1) - 1).Coprime n) :
    n ^ 3 ∣ ∑ k ∈ Ico 1 n, k ^ n := by
  have : NeZero n := ⟨by omega⟩
  have hs : (n : ℤ) ∣ ∑ k ∈ Ico 1 n, (k : ℤ) ^ (n - 1) := by
    -- Multiplication by b permutes the residue classes.
    have h := Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime b u))
      (fun x => x ^ (n - 1))
    simp only [Units.mulLeft_apply, ZMod.coe_unitOfCoprime, mul_pow, ← mul_sum] at h
    have hz : ∑ x : ZMod n, x ^ (n - 1) = 0 := by
      apply (Units.mul_right_eq_zero (ZMod.unitOfCoprime _ v)).mp
      rw [ZMod.coe_unitOfCoprime, Nat.cast_sub (Nat.one_le_pow _ _ hb),
        Nat.cast_pow, Nat.cast_one, sub_mul, h, one_mul, sub_self]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    push_cast
    rw [show Ico 1 n = (range n).erase 0 by ext i; simp; omega,
      sum_erase_eq_sub (mem_range.mpr (by omega)), Nat.cast_zero, zero_pow (by omega),
      sub_zero, ← Fin.sum_univ_eq_sum_range, ← hz]
    cases n with
    | zero => omega
    | succ m =>
      change ∑ x : ZMod (m + 1), (x.val : ZMod (m + 1)) ^ (m + 1 - 1) = _
      simp
  -- The involution k ↦ n - k turns the paired sum into twice the original sum.
  have hreflect : ∑ k ∈ Ico 1 n, ((n : ℤ) - k) ^ n =
      ∑ k ∈ Ico 1 n, (k : ℤ) ^ n := by
    refine sum_bij' (fun k _ => n - k) (fun k _ => n - k) ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [mem_Ico]
      intros
      first | omega | congr 1; omega
  have d := dvd_sum (s := Ico 1 n) (fun k _ => pair_dvd ho (k : ℤ))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hreflect, ← two_mul] at d
  apply ((Nat.coprime_two_right.mpr ho).pow_left 3).dvd_of_dvd_mul_left
  apply Int.natCast_dvd_natCast.mp
  push_cast
  apply (dvd_iff_dvd_of_dvd_sub d).mpr
  rw [pow_succ]
  exact mul_dvd_mul_left _ hs

open OMA.S_oeis_a316348 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a316348.lean#L389-L394 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a316348.main := by
  intro n hn
  have h : a n ∈ {k : ℕ | 1 < k ∧ ∀ m : ℕ, 2 ≤ m → m ≤ n → Nat.gcd k (m ^ k - m) = 1} :=
    Nat.sInf_mem (exists_mem_S n)
  have hk := h.1
  have hc : (2 * (2 ^ (a n - 1) - 1)).Coprime (a n) := by
    rw [Nat.mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact Nat.Coprime.symm (h.2 2 le_rfl hn)
  obtain ⟨u, v⟩ := Nat.coprime_mul_iff_left.mp hc
  exact ⟨hk, cube_dvd hk two_pos (Nat.coprime_two_left.mp u) u v⟩
