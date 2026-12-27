-- Source: https://oeis.org/A224274
-- Credit: @niclorusso
import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1

namespace OeisA224274H1

open Finset

private lemma a_eq_choose_pred (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a224274.a n = (4 * n - 1).choose (n - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 4 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 4 * n - 1 by omega)
  have hs1 : 4 * n - n = 3 * n := by omega
  have hs2 : 4 * n - 1 - (n - 1) = 3 * n := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hf1 : (4 * n).factorial = 4 * n * (4 * n - 1).factorial := by
    have he : 4 * n = (4 * n - 1) + 1 := by omega
    conv_lhs => rw [he, Nat.factorial_succ, ← he]
  have hf2 : n.factorial = n * (n - 1).factorial := by
    have he : n = (n - 1) + 1 := by omega
    conv_lhs => rw [he, Nat.factorial_succ, ← he]
  have hpos : 0 < n * (n - 1).factorial * (3 * n).factorial := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have h4 : 4 * (4 * n - 1).choose (n - 1) = (4 * n).choose n := by
    apply Nat.mul_right_cancel hpos
    calc 4 * (4 * n - 1).choose (n - 1) * (n * (n - 1).factorial * (3 * n).factorial)
        = 4 * n * ((4 * n - 1).choose (n - 1) * (n - 1).factorial * (3 * n).factorial) := by ring
      _ = 4 * n * (4 * n - 1).factorial := by rw [h2]
      _ = (4 * n).factorial := hf1.symm
      _ = (4 * n).choose n * n.factorial * (3 * n).factorial := h1.symm
      _ = (4 * n).choose n * (n * (n - 1).factorial * (3 * n).factorial) := by rw [hf2]; ring
  unfold OMA.S_oeis_a224274.a
  rw [← h4, Nat.mul_div_right _ (by decide : 0 < 4)]

private lemma prod_Ico_one_eq_factorial (m : ℕ) :
    ∏ k ∈ Finset.Ico 1 (m + 1), k = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, mul_comm]

private lemma factorial_mul_prod_Ico (a m : ℕ) :
    a.factorial * ∏ k ∈ Finset.Ico 1 (m + 1), (a + k) = (a + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ← mul_assoc, ih,
      show a + (m + 1) = (a + m) + 1 by omega, Nat.factorial_succ, mul_comm]

private lemma prod_mul_a_eq (n : ℕ) (hn : 1 ≤ n) :
    (∏ k ∈ Finset.Ico 1 n, k) * OMA.S_oeis_a224274.a n =
      ∏ k ∈ Finset.Ico 1 n, (3 * n + k) := by
  rw [a_eq_choose_pred n hn]
  have hn1 : n - 1 + 1 = n := by omega
  have hfac : ∏ k ∈ Finset.Ico 1 n, k = (n - 1).factorial := by
    conv_lhs => rw [← hn1]
    exact prod_Ico_one_eq_factorial (n - 1)
  rw [hfac]
  have hch := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 4 * n - 1 by omega)
  have hsub : 4 * n - 1 - (n - 1) = 3 * n := by omega
  rw [hsub] at hch
  have hprod := factorial_mul_prod_Ico (3 * n) (n - 1)
  rw [hn1, show 3 * n + (n - 1) = 4 * n - 1 by omega] at hprod
  apply Nat.mul_right_cancel (Nat.factorial_pos (3 * n))
  calc (n - 1).factorial * (4 * n - 1).choose (n - 1) * (3 * n).factorial
      = (4 * n - 1).choose (n - 1) * (n - 1).factorial * (3 * n).factorial := by ring
    _ = (4 * n - 1).factorial := hch
    _ = (3 * n).factorial * ∏ k ∈ Finset.Ico 1 n, (3 * n + k) := hprod.symm
    _ = (∏ k ∈ Finset.Ico 1 n, (3 * n + k)) * (3 * n).factorial := mul_comm _ _

private lemma prod_coprime_step (p N : ℕ) (hp : 1 ≤ p) (hN : 1 ≤ N) :
    (∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), k) * OMA.S_oeis_a224274.a (p * N) =
      (∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), (3 * (p * N) + k)) *
        OMA.S_oeis_a224274.a N := by
  have hpN : 1 ≤ p * N := Nat.mul_pos hp hN
  have h1 := prod_mul_a_eq (p * N) hpN
  have h2 := prod_mul_a_eq N hN
  have hpartL := Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (p * N)) (fun k => p ∣ k) (fun k => k)
  have hpartR := Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (p * N)) (fun k => p ∣ k)
    (fun k => 3 * (p * N) + k)
  have hbij1 : ∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => p ∣ k), k =
      ∏ j ∈ Finset.Ico 1 N, (p * j) := by
    refine Finset.prod_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      rcases hk.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp]
      constructor
      · by_contra hj0
        have : j = 0 := by omega
        subst this; omega
      · nlinarith
    · intro k1 hk1 k2 hk2 hdiv
      simp only [Finset.mem_filter] at hk1 hk2
      rcases hk1.2 with ⟨j1, rfl⟩
      rcases hk2.2 with ⟨j2, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp] at hdiv
      rw [hdiv]
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨p * j, ?_, Nat.mul_div_cancel_left _ hp⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.mul_pos hp hj.1, Nat.mul_lt_mul_of_pos_left hj.2 hp⟩, dvd_mul_right p j⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact (Nat.mul_div_cancel' hk.2).symm
  have hbij2 : ∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => p ∣ k), (3 * (p * N) + k) =
      ∏ j ∈ Finset.Ico 1 N, (p * (3 * N + j)) := by
    refine Finset.prod_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      rcases hk.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp]
      constructor
      · by_contra hj0
        have : j = 0 := by omega
        subst this; omega
      · nlinarith
    · intro k1 hk1 k2 hk2 hdiv
      simp only [Finset.mem_filter] at hk1 hk2
      rcases hk1.2 with ⟨j1, rfl⟩
      rcases hk2.2 with ⟨j2, rfl⟩
      rw [Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp] at hdiv
      rw [hdiv]
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨p * j, ?_, Nat.mul_div_cancel_left _ hp⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.mul_pos hp hj.1, Nat.mul_lt_mul_of_pos_left hj.2 hp⟩, dvd_mul_right p j⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      have hdiv := Nat.mul_div_cancel' hk.2
      rw [mul_add, hdiv]; ring
  rw [Finset.prod_mul_distrib] at hbij1 hbij2
  have hCpos : 0 < (∏ _j ∈ Finset.Ico 1 N, p) * (∏ j ∈ Finset.Ico 1 N, j) := by
    apply Nat.mul_pos
    · exact Finset.prod_pos fun _ _ => hp
    · exact Finset.prod_pos fun j hj => (Finset.mem_Ico.mp hj).1
  apply Nat.mul_left_cancel hCpos
  calc (∏ _j ∈ Finset.Ico 1 N, p) * (∏ j ∈ Finset.Ico 1 N, j) *
        ((∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), k) * OMA.S_oeis_a224274.a (p * N))
      = ((∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => p ∣ k), k) *
          (∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), k)) * OMA.S_oeis_a224274.a (p * N) := by
          rw [hbij1]; ring
    _ = (∏ k ∈ Finset.Ico 1 (p * N), k) * OMA.S_oeis_a224274.a (p * N) := by rw [hpartL]
    _ = ∏ k ∈ Finset.Ico 1 (p * N), (3 * (p * N) + k) := h1
    _ = (∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => p ∣ k), (3 * (p * N) + k)) *
          (∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), (3 * (p * N) + k)) := hpartR.symm
    _ = (∏ _j ∈ Finset.Ico 1 N, p) * (∏ j ∈ Finset.Ico 1 N, (3 * N + j)) *
          (∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), (3 * (p * N) + k)) := by rw [hbij2]
    _ = (∏ _j ∈ Finset.Ico 1 N, p) * ((∏ j ∈ Finset.Ico 1 N, j) * OMA.S_oeis_a224274.a N) *
          (∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), (3 * (p * N) + k)) := by rw [h2]
    _ = (∏ _j ∈ Finset.Ico 1 N, p) * (∏ j ∈ Finset.Ico 1 N, j) *
          ((∏ k ∈ (Finset.Ico 1 (p * N)).filter (fun k => ¬ p ∣ k), (3 * (p * N) + k)) *
            OMA.S_oeis_a224274.a N) := by ring

private lemma prod_one_add_sq_zero {α : Type*} [CommRing α] {c : α} (hc : c * c = 0)
    (s : Finset ℕ) (f : ℕ → α) :
    ∏ k ∈ s, (1 + c * f k) = 1 + c * ∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
    have hkill : c * f a * (c * ∑ k ∈ s, f k) = 0 := by
      calc c * f a * (c * ∑ k ∈ s, f k) = (c * c) * (f a * ∑ k ∈ s, f k) := by ring
        _ = 0 := by rw [hc, zero_mul]
    calc (1 + c * f a) * (1 + c * ∑ k ∈ s, f k)
        = 1 + c * (f a + ∑ k ∈ s, f k) + c * f a * (c * ∑ k ∈ s, f k) := by ring
      _ = 1 + c * (f a + ∑ k ∈ s, f k) := by rw [hkill, add_zero]

private lemma a_pow_step_zmod (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 1 ≤ d) :
    (OMA.S_oeis_a224274.a (p ^ (d + 1)) : ZMod (p ^ 4)) =
      (OMA.S_oeis_a224274.a (p ^ d) : ZMod (p ^ 4)) := by
  classical
  set N := p ^ d
  set M := p * N
  have hM : M = p ^ (d + 1) := by dsimp only [M, N]; rw [pow_succ']
  rw [← hM]
  set S := (Finset.Ico 1 M).filter (fun k => ¬ p ∣ k)
  let R := ZMod (p ^ 4)
  have hNpos : 1 ≤ N := Nat.one_le_pow d p hp.pos
  have hstep := prod_coprime_step p N hp.one_le hNpos
  have hstepR : (∏ k ∈ S, (k : R)) * (OMA.S_oeis_a224274.a M : R) =
      (∏ k ∈ S, ((3 * M + k : ℕ) : R)) * (OMA.S_oeis_a224274.a N : R) := by
    dsimp only [R]
    rw [← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg (fun x : ℕ => (x : ZMod (p ^ 4))) hstep
  have hM2_dvd : p ^ 4 ∣ M * M := by
    rw [hM, ← pow_add]
    exact pow_dvd_pow p (by omega : 4 ≤ d + 1 + (d + 1))
  have hM2_zero : ((M : R)) * ((M : R)) = 0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff (M * M) (p ^ 4)).mpr hM2_dvd
  set c : R := ((3 * M : ℕ) : R)
  have hcM : c * (M : R) = 0 := by
    dsimp only [c]; rw [Nat.cast_mul, mul_assoc, hM2_zero, mul_zero]
  have hc2 : c * c = 0 := by
    dsimp only [c]; rw [Nat.cast_mul]; calc
      (3 : R) * (M : R) * ((3 : R) * (M : R)) = (9 : R) * ((M : R) * (M : R)) := by ring
      _ = 0 := by rw [hM2_zero, mul_zero]
  have hunit : ∀ k ∈ S, IsUnit (k : R) := by
    intro k hk
    have hndvd : ¬ p ∣ k := (Finset.mem_filter.mp hk).2
    have hcop : Nat.Coprime k (p ^ 4) :=
      ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right 4
    exact (ZMod.isUnit_iff_coprime k (p ^ 4)).mpr hcop
  let invR : ℕ → R := fun k => if h : IsUnit (k : R) then ((h.unit⁻¹ : Rˣ) : R) else 0
  have hmul_inv : ∀ k ∈ S, (k : R) * invR k = 1 := by
    intro k hk
    have hu := hunit k hk
    dsimp only [invR]
    rw [dif_pos hu]
    exact hu.mul_val_inv
  have hprod_eq : ∏ k ∈ S, ((3 * M + k : ℕ) : R) =
      (∏ k ∈ S, (k : R)) * ∏ k ∈ S, (1 + c * invR k) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    calc ((3 * M + k : ℕ) : R) = c + (k : R) := by rw [Nat.cast_add]
      _ = (k : R) * (1 + c * invR k) := by
        rw [mul_add, mul_one, mul_left_comm (k : R) c (invR k), hmul_inv k hk, mul_one, add_comm]
  rw [prod_one_add_sq_zero hc2] at hprod_eq
  -- Pair k with M - k on S to prove c * ∑ k ∈ S, invR k = 0
  have hmem_sub : ∀ k ∈ S, M - k ∈ S := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hdvd
    have hM_dvd : p ∣ M := dvd_mul_right p N
    have hk_eq : k = M - (M - k) := by omega
    rw [hk_eq] at hk
    exact hk.2 (Nat.dvd_sub hM_dvd hdvd)
  have hsum_pair : ∑ k ∈ S, invR (M - k) = ∑ k ∈ S, invR k := by
    refine Finset.sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
    · exact hmem_sub
    · intro k1 hk1 k2 hk2 h
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1).2
      omega
    · intro k hk
      refine ⟨M - k, hmem_sub k hk, ?_⟩
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
      omega
    · intro _ _; rfl
  have h2sum : (2 : R) * (c * ∑ k ∈ S, invR k) = 0 := by
    have hadd : (2 : R) * (c * ∑ k ∈ S, invR k) =
        c * ∑ k ∈ S, (invR k + invR (M - k)) := by
      rw [Finset.sum_add_distrib, hsum_pair]; ring
    rw [hadd]
    have hterm : ∀ k ∈ S, invR k + invR (M - k) = (M : R) * (invR k * invR (M - k)) := by
      intro k hk
      have hk_le : k ≤ M := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2.le
      have hMk : ((M - k : ℕ) : R) + (k : R) = (M : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hk_le]
      calc invR k + invR (M - k)
          = ((M - k : ℕ) : R) * invR (M - k) * invR k + (k : R) * invR k * invR (M - k) := by
            rw [hmul_inv (M - k) (hmem_sub k hk), hmul_inv k hk, one_mul, one_mul]
        _ = (((M - k : ℕ) : R) + (k : R)) * (invR k * invR (M - k)) := by ring
        _ = (M : R) * (invR k * invR (M - k)) := by rw [hMk]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, hcM, zero_mul]
  have h2unit : IsUnit (2 : R) := by
    have hcop : Nat.Coprime 2 (p ^ 4) := by
      apply Nat.Coprime.pow_right
      exact (hp.coprime_iff_not_dvd.mpr (by
        intro h2
        have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega)).symm
    exact (ZMod.isUnit_iff_coprime 2 (p ^ 4)).mpr hcop
  have hcsum : c * ∑ k ∈ S, invR k = 0 := h2unit.mul_right_eq_zero.mp h2sum
  rw [hcsum, add_zero, mul_one] at hprod_eq
  rw [hprod_eq] at hstepR
  have hUunit : IsUnit (∏ k ∈ S, (k : R)) :=
    Finset.prod_induction (fun k : ℕ => (k : R)) (fun x : R => IsUnit x)
      (fun _ _ ha hb => IsUnit.mul ha hb) isUnit_one hunit
  exact hUunit.mul_left_cancel hstepR

private lemma a_pow_eq_a_zmod (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ e : ℕ, 1 ≤ e →
      (OMA.S_oeis_a224274.a (p ^ e) : ZMod (p ^ 4)) =
        (OMA.S_oeis_a224274.a p : ZMod (p ^ 4))
  | 0, h => by omega
  | 1, _ => by simp
  | d + 2, _ => by
    rw [a_pow_step_zmod p (d + 1) hp hp5 (by omega)]
    exact a_pow_eq_a_zmod p hp hp5 (d + 1) (by omega)

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq (n : ℕ) : ∀ k, fastChoose n k = Nat.choose n k
  | 0 => by simp [fastChoose]
  | k + 1 => by
    simp only [fastChoose, fastChoose_eq n k]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def checkPrimes : Bool :=
  (List.range 296).all fun i =>
    let p := 5 + i
    if p.minFac == p then
      (fastChoose (4 * p) p / 4) % (p ^ 4) != 1
    else true

private lemma checkPrimes_true : checkPrimes = true := by decide +kernel

end OeisA224274H1

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p e hp300 hp hp5 he2 hmod
  have hdvd : p ^ 4 ∣ (p ^ e) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega : 4 ≤ e * 3)
  have hmod4 : OMA.S_oeis_a224274.a (p ^ e) ≡ 1 [MOD p ^ 4] :=
    Nat.ModEq.of_dvd hdvd hmod
  have hz1 : (OMA.S_oeis_a224274.a (p ^ e) : ZMod (p ^ 4)) = (1 : ZMod (p ^ 4)) := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod4
  rw [OeisA224274H1.a_pow_eq_a_zmod p hp hp5 e (by omega)] at hz1
  have hmodp : OMA.S_oeis_a224274.a p ≡ 1 [MOD p ^ 4] :=
    (ZMod.natCast_eq_natCast_iff (OMA.S_oeis_a224274.a p) 1 (p ^ 4)).mp (by simpa using hz1)
  have hlt : 1 < p ^ 4 := by
    calc 1 < 5 ^ 4 := by decide
      _ ≤ p ^ 4 := Nat.pow_le_pow_left hp5 4
  have hrem : OMA.S_oeis_a224274.a p % p ^ 4 = 1 := by
    change OMA.S_oeis_a224274.a p % p ^ 4 = 1 % p ^ 4 at hmodp
    rwa [Nat.mod_eq_of_lt hlt] at hmodp
  have hmem : p - 5 ∈ List.range 296 := List.mem_range.mpr (by omega)
  have hchk := (List.all_eq_true.mp OeisA224274H1.checkPrimes_true) (p - 5) hmem
  have hp_eq : 5 + (p - 5) = p := by omega
  have hmf : p.minFac = p := hp.minFac_eq
  simp only [hp_eq, hmf, beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hchk
  rw [OeisA224274H1.fastChoose_eq] at hchk
  exact hchk hrem
