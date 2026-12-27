import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

private noncomputable def phi (k : ℕ) : ℤ :=
  Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ)

private def p (m : ℕ) : ℕ := (2 * m) ^ 4 + 1

private lemma eval_eight_mul {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (Polynomial.cyclotomic (8 * k) R).eval x =
      (Polynomial.cyclotomic (2 * k) R).eval (x ^ 4) := by
  have h1 := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
    (show 2 ∣ 4 * k from ⟨2 * k, by ring⟩) R
  have h2 := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
    (show 2 ∣ 2 * k from ⟨k, by ring⟩) R
  rw [← show 4 * k * 2 = 8 * k by ring, ← h1, Polynomial.expand_eval,
    ← show 2 * k * 2 = 4 * k by ring, ← h2, Polynomial.expand_eval, ← pow_mul]

open Polynomial in
private lemma large_base (j k : ℕ) (hj : 3 ≤ j) (hk : 0 < k) :
    ((eval ((2 : ℤ) ^ j) (cyclotomic (8 * k) ℤ) : ℤ) : ZMod 512) = 1 := by
  have he := cyclotomic.eval_apply ((2 : ℤ) ^ j) (8 * k) (Int.castRingHom (ZMod 512))
  change eval ((((2 : ℤ) ^ j) : ℤ) : ZMod 512) (cyclotomic (8 * k) (ZMod 512)) =
    ((eval ((2 : ℤ) ^ j) (cyclotomic (8 * k) ℤ) : ℤ) : ZMod 512) at he
  rw [← he]
  push_cast
  rw [eval_eight_mul, ← pow_mul, show j * 4 = 9 + (j * 4 - 9) by omega, pow_add,
    show (2 : ZMod 512) ^ 9 = 0 by decide, zero_mul, ← coeff_zero_eq_eval_zero]
  exact cyclotomic_coeff_zero _ (by omega)

private noncomputable def residue (k : ℕ) : ZMod 512 := by
  classical
  exact if Squarefree k then (if Even k.primeFactors.card then 17 else 241) else 1

private lemma phi_residue (k : ℕ) (hk : Odd k) :
    (phi k : ZMod 512) = residue k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hpos : 0 < k := by obtain ⟨t, ht⟩ := hk; omega
    by_cases h1 : k = 1
    · subst k
      have he : phi 1 = 17 := by
        unfold phi
        rw [eval_eight_mul]
        norm_num [Polynomial.cyclotomic_two]
      simp [he, residue]
    let q := k.minFac
    let j := k / q
    have hq : q.Prime := Nat.minFac_prime h1
    have hqk : q ∣ k := Nat.minFac_dvd k
    have hjk : j * q = k := Nat.div_mul_cancel hqk
    have hjlt : j < k := Nat.div_lt_self hpos hq.one_lt
    have hjpos : 0 < j := by
      by_contra hz
      rw [Nat.eq_zero_of_not_pos hz, zero_mul] at hjk
      exact hpos.ne' hjk.symm
    have hjodd : Odd j := by
      have hh : Odd (j * q) := by rw [hjk]; exact hk
      exact (Nat.odd_mul.mp hh).1
    have hq3 : 3 ≤ q := by
      have hq2 : q ≠ 2 := by
        intro h
        have hh : 2 ∣ k := h ▸ hqk
        exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr hh)
      have := hq.two_le
      omega
    have hindex : 8 * j * q = 8 * k := by rw [mul_assoc, hjk]
    have hbase := large_base q j hq3 hjpos
    by_cases hd : q ∣ 8 * j
    · have he := congrArg (Polynomial.eval (2 : ℤ))
        (Polynomial.cyclotomic_expand_eq_cyclotomic hq hd ℤ)
      rw [Polynomial.expand_eval, hindex] at he
      have hqj : q ∣ j := by
        rcases hq.dvd_mul.mp hd with h8 | hgood
        · have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from h8)
          have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
          omega
        · exact hgood
      have hns : ¬ Squarefree k := by
        intro hs
        have hsq : q * q ∣ k := by rw [← hjk]; exact Nat.mul_dvd_mul_right hqj q
        exact hq.ne_one (Nat.isUnit_iff.mp (hs q hsq))
      rw [residue, if_neg hns]
      unfold phi
      rwa [he] at hbase
    · have hqj : ¬ q ∣ j := fun h => hd (dvd_mul_of_dvd_right h 8)
      have hcop : Nat.Coprime j q := (hq.coprime_iff_not_dvd.mpr hqj).symm
      have hsq : Squarefree k ↔ Squarefree j := by
        rw [← hjk, Nat.squarefree_mul hcop]
        exact ⟨And.left, fun h => ⟨h, hq.squarefree⟩⟩
      have hpf : k.primeFactors = insert q j.primeFactors := by
        ext s
        simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hs, hsk, _⟩
          rw [← hjk] at hsk
          rcases hs.dvd_mul.mp hsk with hsj | hsq
          · exact Or.inr ⟨hs, hsj, by omega⟩
          · exact Or.inl ((Nat.dvd_prime hq).mp hsq |>.resolve_left hs.ne_one)
        · rintro (rfl | ⟨hs, hsj, _⟩)
          · exact ⟨hq, hqk, by omega⟩
          · exact ⟨hs, hjk ▸ dvd_mul_of_dvd_left hsj q, by omega⟩
      have hmem : q ∉ j.primeFactors := fun h => hqj (Nat.mem_primeFactors.mp h).2.1
      have hcard : k.primeFactors.card = j.primeFactors.card + 1 := by
        rw [hpf, Finset.card_insert_of_notMem hmem]
      have he := congrArg (Polynomial.eval (2 : ℤ))
        (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hd ℤ)
      rw [Polynomial.expand_eval, Polynomial.eval_mul, hindex] at he
      rw [he, Int.cast_mul] at hbase
      change (phi k : ZMod 512) * (phi j : ZMod 512) = 1 at hbase
      rw [ih j hjlt hjodd] at hbase
      by_cases hs : Squarefree j
      · rw [residue, if_pos hs] at hbase
        rw [residue, if_pos (hsq.mpr hs), hcard]
        by_cases hp : Even j.primeFactors.card
        · have hn : ¬ Even (j.primeFactors.card + 1) := by
            obtain ⟨a, ha⟩ := hp
            rintro ⟨b, hb⟩
            omega
          rw [if_pos hp] at hbase
          rw [if_neg hn]
          calc
            (phi k : ZMod 512) = ((phi k : ZMod 512) * 17) * 241 := by
              rw [mul_assoc, show (17 : ZMod 512) * 241 = 1 by decide, mul_one]
            _ = 241 := by rw [hbase, one_mul]
        · have hn : Even (j.primeFactors.card + 1) := by
            obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hp
            exact ⟨a + 1, by omega⟩
          rw [if_neg hp] at hbase
          rw [if_pos hn]
          calc
            (phi k : ZMod 512) = ((phi k : ZMod 512) * 241) * 17 := by
              rw [mul_assoc, show (241 : ZMod 512) * 17 = 1 by decide, mul_one]
            _ = 17 := by rw [hbase, one_mul]
      · rw [residue, if_neg hs, mul_one] at hbase
        simpa only [residue, if_neg (hs ∘ hsq.mp)] using hbase


private lemma p_mod_256 (m : ℕ) (hm : Odd m) : p m % 256 = 17 := by
  obtain ⟨j, rfl⟩ := hm
  rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have he : p (2 * (t + t) + 1) =
        17 + 256 * (t + 6 * t ^ 2 + 16 * t ^ 3 + 16 * t ^ 4) := by
      unfold p
      ring
    rw [he]
    omega
  · have he : p (2 * (2 * t + 1) + 1) =
        17 + 256 * (5 + 27 * t + 54 * t ^ 2 + 48 * t ^ 3 + 16 * t ^ 4) := by
      unfold p
      ring
    rw [he]
    omega

private lemma p_sq_mod_512 (m : ℕ) (hm : Odd m) : (p m : ZMod 512) ^ 2 = 289 := by
  have h := Nat.mod_add_div (p m) 256
  rw [p_mod_256 m hm] at h
  have he : p m ^ 2 = 289 + 512 * (17 * (p m / 256) + 128 * (p m / 256) ^ 2) := by
    calc
      p m ^ 2 = (17 + 256 * (p m / 256)) ^ 2 := congrArg (· ^ (2 : ℕ)) h.symm
      _ = _ := by ring
  have hh := congrArg (fun n : ℕ => (n : ZMod 512)) he
  push_cast at hh
  simpa [show (512 : ZMod 512) = 0 by decide] using hh

private noncomputable def cofactorResidue (k : ℕ) : ℕ := by
  classical
  exact if Squarefree k then (if Even k.primeFactors.card then 241 else 465) else 225

private lemma cofactor_mod (m k r : ℕ) (hm : Odd m) (hk : Odd k)
    (h : phi k = (p m : ℤ) ^ 2 * (r : ℤ)) :
    r % 512 = cofactorResidue k := by
  classical
  have he := phi_residue k hk
  rw [h] at he
  push_cast at he
  rw [p_sq_mod_512 m hm] at he
  have hcast : (r : ZMod 512) = (cofactorResidue k : ZMod 512) := by
    calc
      (r : ZMod 512) = 225 * (289 * (r : ZMod 512)) := by
        rw [← mul_assoc, show (225 : ZMod 512) * 289 = 1 by decide, one_mul]
      _ = 225 * residue k := by rw [he]
      _ = _ := by
        unfold residue cofactorResidue
        split_ifs <;> decide
  have hmod := (ZMod.natCast_eq_natCast_iff' r (cofactorResidue k) 512).mp hcast
  rw [hmod, Nat.mod_eq_of_lt]
  unfold cofactorResidue
  split_ifs <;> decide

private lemma p_ne_r (m k r : ℕ) (hm : Odd m) (hr : r % 512 = cofactorResidue k) :
    p m ≠ r := by
  classical
  intro h
  have hh := p_mod_256 m hm
  rw [h] at hh
  unfold cofactorResidue at hr
  split_ifs at hr <;> omega

private lemma phi_lower (k : ℕ) (hk : Odd k) (hkbig : 1 < k) :
    (15 : ℤ) ^ k.totient < phi k := by
  have h := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (n := 2 * k) (q := 16) (by omega) (by decide)
  rw [Nat.totient_two_mul_of_odd hk] at h
  have hnonneg : 0 ≤ Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) :=
    Polynomial.cyclotomic_nonneg _ (by norm_num)
  have hc : ((15 : ℕ) ^ k.totient : ℤ) <
      ((Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ)).natAbs : ℤ) := by
    exact_mod_cast h
  rw [Int.natAbs_of_nonneg hnonneg] at hc
  unfold phi
  rw [eval_eight_mul]
  norm_num at hc ⊢
  exact hc

private lemma totient_of_small_cofactor (m k r : ℕ) (hk : Odd k) (hkbig : 1 < k)
    (hpow : p m ^ 2 < 2 ^ k) (hr : r < p m)
    (hphi : phi k = (p m : ℤ) ^ 2 * (r : ℤ)) :
    5 * k.totient < 2 * k := by
  have hp : 0 < (p m : ℤ) := by unfold p; positivity
  have hrZ : (r : ℤ) < (p m : ℤ) := by exact_mod_cast hr
  have hpowZ : (p m : ℤ) ^ 2 < (2 : ℤ) ^ k := by exact_mod_cast hpow
  have hlow := phi_lower k hk hkbig
  rw [hphi] at hlow
  have hcube : (15 : ℤ) ^ k.totient < (p m : ℤ) ^ 3 := by
    refine hlow.trans ?_
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left hrZ (by positivity)
  have h := calc
    ((2 : ℤ) ^ 15) ^ k.totient ≤ ((15 : ℤ) ^ 4) ^ k.totient :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = ((15 : ℤ) ^ k.totient) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm 4]
    _ < ((p m : ℤ) ^ 3) ^ 4 := pow_lt_pow_left₀ hcube (by positivity) (by decide)
    _ = ((p m : ℤ) ^ 2) ^ 6 := by ring
    _ < ((2 : ℤ) ^ k) ^ 6 := pow_lt_pow_left₀ hpowZ (by positivity) (by decide)
  rw [← pow_mul, ← pow_mul] at h
  have hn : (2 : ℕ) ^ (15 * k.totient) < 2 ^ (k * 6) := by exact_mod_cast h
  have hcoef := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hn
  omega

private def expo (k : ℕ) : ℕ := if k % 4 = 1 then k + 1 else k - 1
private def offset (m k : ℕ) : ℕ :=
  if k % 4 = 1 then m * (p m + 4) else m ^ 3 * (3 * p m + 4)
private def signedOffset (m k : ℕ) : ℤ :=
  if (m / 2 + k / 4) % 2 = 0 then offset m k else -(offset m k : ℤ)
private def liftDifference (m k : ℕ) : ℤ := 2 ^ expo k - signedOffset m k
private def divisor (m : ℕ) : ℤ := (p m : ℤ) ^ 2

private def Dual (m k : ℕ) : Prop :=
  if m % 4 = 1 then
    orderOf (m : ZMod (p m)) = k ∧ (4 * m ^ k + k * p m) % p m ^ 2 = 4
  else
    orderOf (m : ZMod (p m)) = 2 * k ∧ (4 * m ^ k + 4) % p m ^ 2 = k * p m

private structure Residual (m k : ℕ) (c q : ℤ) : Prop where
  m_large : 120000 < m
  m_odd : Odd m
  prime : (p m).Prime
  k_odd : Odd k
  k_large : 181 < k
  totient_large : 80 ≤ k.totient
  k_dvd : k ∣ m ^ 4
  order_two : orderOf (2 : ZMod (p m)) = 8 * k
  dual_congruence : Dual m k
  order_bound : (if k % 4 = 1 then 3 * p m ^ 2 else p m ^ 2) < 2 ^ k
  cyclotomic_quotient : phi k = divisor m * c
  c_large : 1000000 ≤ c
  c_bound : (15 : ℤ) ^ k.totient < c * (2 : ℤ) ^ k
  prime_factors : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ c →
    Odd r ∧ (8 * k ∣ r - 1 ∨
      (r ∣ k ∧ (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) ∧ ¬ (r : ℤ) ^ 2 ∣ c))
  power_quotient : liftDifference m k = divisor m * q
  q_pos : 0 < q
  q_mod_256 : q % 256 = (-225 * signedOffset m k) % 256
  q_mod_p_minus_one_sq :
    q ≡ (3 - 2 * (p m : ℤ)) * liftDifference m k [ZMOD ((p m : ℤ) - 1) ^ 2]

private lemma bounded_div_of_phi (m k : ℕ) (hk : 0 < k) (hkm : k ∣ m ^ 4)
    (hodd : Odd m) (hp : (p m).Prime)
    (hord : orderOf (2 : ZMod (p m)) = 8 * k)
    (hdvd : divisor m ∣ phi k) :
    p m ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1 := by
  let p' := p m
  have hfactor := Polynomial.cyclotomic.dvd_X_pow_sub_one (8 * k) ℤ
  have hpow : divisor m ∣ (2 : ℤ) ^ (8 * k) - 1 := by
    have hh := Polynomial.eval_dvd (x := (2 : ℤ)) hfactor
    simp [phi] at hdvd
    exact dvd_trans hdvd (by simpa using hh)
  have hsplit : (2 : ℤ) ^ (8 * k) - 1 = (2 ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) := by
    rw [show 8 * k = (4 * k) * 2 by omega, pow_mul]
    ring
  have hnot : ¬ p' ∣ (2 : ℕ) ^ (4 * k) - 1 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ p').mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 1 ≤ (2 : ℕ))), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero] at hz
    norm_num at hz
    have hh := orderOf_dvd_of_pow_eq_one hz
    rw [hord] at hh
    exact (by omega : ¬ 8 * k ≤ 4 * k) (Nat.le_of_dvd (by omega) hh)
  have hc : Nat.Coprime (p' ^ 2) ((2 : ℕ) ^ (4 * k) - 1) :=
    (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
  rw [hsplit] at hpow
  have hnat : p' ^ 2 ∣ ((2 : ℕ) ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) := by
    have hcast : ((p' ^ 2 : ℕ) : ℤ) ∣
        ((((2 : ℕ) ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.one_le_pow _ _ (by decide : 1 ≤ (2 : ℕ))]
      exact hpow
    exact_mod_cast hcast
  have hd := hc.dvd_of_dvd_mul_left hnat
  obtain ⟨t, ht⟩ := hkm
  have hodd_t : Odd t := by
    have hm4 : Odd (m ^ 4) := hodd.pow
    rw [ht, Nat.odd_mul] at hm4
    exact hm4.2
  have hplus := hodd_t.add_dvd_pow_add_pow ((2 : ℤ) ^ (4 * k)) 1
  rw [one_pow, ← pow_mul, show (4 * k) * t = 4 * (k * t) by ring, ← ht] at hplus
  have hN : (2 : ℕ) ^ (4 * k) + 1 ∣ 2 ^ (4 * m ^ 4) + 1 := by exact_mod_cast hplus
  exact dvd_trans hd hN

private lemma factor_order_iff (k s : ℕ) (hk : 0 < k) (hs : s.Prime) :
    (s : ℤ) ∣ phi k ↔ orderOf (2 : ZMod s) = ordCompl[s] (8 * k) := by
  let : Fact s.Prime := ⟨hs⟩
  let d := ordCompl[s] (8 * k)
  let a := (8 * k).factorization s
  have he : s ^ a * d = 8 * k := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hdnd : ¬ s ∣ d := Nat.not_dvd_ordCompl hs (by omega)
  let : NeZero (d : ZMod s) := ⟨fun hz => hdnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (phi k : ZMod s) = 0 ↔ _
  have hev :
      (Polynomial.cyclotomic (8 * k) (ZMod s)).eval 2 = (phi k : ZMod s) := by
    have heval := Polynomial.cyclotomic.eval_apply (2 : ℤ) (8 * k) (Int.castRingHom (ZMod s))
    simpa [phi] using heval
  rw [← hev, ← Polynomial.IsRoot.def]
  have hroot : (Polynomial.cyclotomic (8 * k) (ZMod s)).IsRoot 2 ↔
      IsPrimitiveRoot (2 : ZMod s) d := by
    conv_lhs => rw [← he]
    exact Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP
  exact hroot.trans IsPrimitiveRoot.iff_orderOf

private lemma no_small_order (m k r : ℕ) (hk : 0 < k)
    (hp : (p m).Prime) (hr : r.Prime) (h : phi k = (p m : ℤ) ^ 2 * (r : ℤ)) :
    ∀ s : ℕ, s.Prime → s < p m → s < r →
      orderOf (2 : ZMod s) ≠ ordCompl[s] (8 * k) := by
  intro s hs hsp hsr ho
  have hd := (factor_order_iff k s hk hs).mpr ho
  obtain ⟨t, ht⟩ := hd
  have hn : s ∣ p m ^ 2 * r := by
    refine ⟨t.natAbs, ?_⟩
    have he := congrArg Int.natAbs (h.symm.trans ht)
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using he
  rcases hs.dvd_mul.mp hn with hpd | hrd
  · have he := (Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow hpd)
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hs hr).mp hrd
    omega

private lemma cofactor_order (m k r : ℕ) (hk : 0 < k) (hr : r.Prime)
    (hrk : 16 * k ∣ r - 1) (h : phi k = (p m : ℤ) ^ 2 * (r : ℤ)) :
    orderOf (2 : ZMod r) = 8 * k := by
  have hle := Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) hrk
  have hn : ¬ r ∣ 8 * k := by
    intro hd
    have := Nat.le_of_dvd (show 0 < 8 * k by omega) hd
    omega
  have hd : (r : ℤ) ∣ phi k := by rw [h]; exact dvd_mul_left _ _
  have ho := (factor_order_iff k r hk hr).mp hd
  simpa only [Nat.factorization_eq_zero_of_not_dvd hn, pow_zero, Nat.div_one] using ho

private lemma cofactor_order_does_not_lift (m k r : ℕ) (hk : 0 < k)
    (hp : (p m).Prime) (hr : r.Prime) (hkr : 8 * k < r) (hne : p m ≠ r)
    (horder : orderOf (2 : ZMod r) = 8 * k)
    (hphi : phi k = (p m : ℤ) ^ 2 * (r : ℤ)) :
    ¬ ((r : ℤ) ^ 2 ∣ (2 : ℤ) ^ (8 * k) - 1) := by
  classical
  let value (d : ℕ) := Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic d ℤ)
  let rest := ∏ d ∈ (8 * k).divisors.erase (8 * k), value d
  have hmem : 8 * k ∈ (8 * k).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hwhole := congrArg (Polynomial.eval (2 : ℤ))
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 8 * k) ℤ)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hwhole
  change (∏ d ∈ (8 * k).divisors, value d) = (2 : ℤ) ^ (8 * k) - 1 at hwhole
  rw [← Finset.mul_prod_erase _ value hmem] at hwhole
  change phi k * rest = (2 : ℤ) ^ (8 * k) - 1 at hwhole
  let : Fact r.Prime := ⟨hr⟩
  have hrZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hnr : ¬ (r : ℤ) ∣ rest := by
    intro hd
    obtain ⟨d, hd, hdvd⟩ := (hrZ.dvd_finsetProd_iff value).mp hd
    obtain ⟨hne, hdmem⟩ := Finset.mem_erase.mp hd
    have hddvd := (Nat.mem_divisors.mp hdmem).1
    have hpos := Nat.pos_of_dvd_of_pos hddvd (by omega : 0 < 8 * k)
    have hle := Nat.le_of_dvd (by omega : 0 < 8 * k) hddvd
    have hnd : ¬ r ∣ d := fun h => (not_le_of_gt (hle.trans_lt hkr)) (Nat.le_of_dvd hpos h)
    let : NeZero (d : ZMod r) := ⟨fun hz => hnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
    have hz : (value d : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hroot : (Polynomial.cyclotomic d (ZMod r)).IsRoot 2 := by
      rw [Polynomial.IsRoot.def]
      have he := Polynomial.cyclotomic.eval_apply (2 : ℤ) d (Int.castRingHom (ZMod r))
      exact (by simpa [value] using he.trans hz)
    exact hne ((Polynomial.isRoot_cyclotomic_iff.mp hroot).eq_orderOf.trans horder)
  intro h2
  rw [← hwhole, hphi] at h2
  have hcancel : (r : ℤ) * r ∣ (r : ℤ) * ((p m : ℤ) ^ 2 * rest) := by
    simpa only [sq, mul_comm, mul_left_comm, mul_assoc] using h2
  have hdiv := (mul_dvd_mul_iff_left (show (r : ℤ) ≠ 0 by exact_mod_cast hr.ne_zero)).mp hcancel
  have hd := (hrZ.dvd_or_dvd hdiv).resolve_right hnr
  have hdN : r ∣ p m ^ 2 := by exact_mod_cast hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdN)).symm

private lemma prod_support_lower (s t : Finset ℕ) (g : ℕ → ℚ)
    (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (hs : ∀ n ∉ t, g n = 1) :
    (∏ n ∈ t, g n) ≤ ∏ n ∈ s, g n := by
  have he : (∏ n ∈ t, g n) = ∏ n ∈ s ∪ t, g n :=
    Finset.prod_subset Finset.subset_union_right (fun n _ hn => hs n hn)
  rw [he]
  exact Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
    (fun n _ => h0 n) (fun n _ _ => h1 n)

private lemma index_of_many_factors (k : ℕ) (hk : Odd k)
    (hc : 5 ≤ k.primeFactors.card) : 15015 ≤ k := by
  let small : Finset ℕ := {3, 5, 7, 11}
  let g (s : ℕ) : ℚ := if s ∈ small then (s : ℚ) / 13 else 1
  have hg0 (s : ℕ) : 0 ≤ g s := by unfold g; split_ifs <;> positivity
  have hg1 (s : ℕ) : g s ≤ 1 := by
    by_cases hs : s ∈ small
    · have hs' : s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 11 := by simpa [small] using hs
      simp only [g, if_pos hs]
      have hle : (s : ℚ) ≤ 13 := by
        exact_mod_cast (show s ≤ 13 by omega)
      linarith
    · simp [g, hs]
  have hgout (s : ℕ) (hs : s ∉ small) : g s = 1 := if_neg hs
  have hpoint (s : ℕ) (hs : s ∈ k.primeFactors) : 13 * g s ≤ (s : ℚ) := by
    by_cases hm : s ∈ small
    · simp only [g, if_pos hm]
      linarith
    · have ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hs
      have hn2 : s ≠ 2 := by
        intro h
        rw [h] at hdvd
        exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr hdvd)
      have hlow : 13 ≤ s := by
        by_contra! hl
        interval_cases s <;> norm_num [small] at *
      rw [hgout s hm, mul_one]
      exact_mod_cast hlow
  have hpointwise := Finset.prod_le_prod
    (fun s (_ : s ∈ k.primeFactors) =>
      mul_nonneg (by norm_num : (0 : ℚ) ≤ 13) (hg0 s)) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hpointwise
  have hsmall : (∏ s ∈ small, g s) = (3 / 13 : ℚ) * (5 / 13) * (7 / 13) * (11 / 13) := by
    decide +kernel
  have hbig : (15015 : ℚ) ≤ ∏ s ∈ k.primeFactors, (s : ℚ) := by
    calc
      (15015 : ℚ) = (13 : ℚ) ^ 5 * (∏ s ∈ small, g s) := by rw [hsmall]; norm_num
      _ ≤ (13 : ℚ) ^ k.primeFactors.card * (∏ s ∈ k.primeFactors, g s) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hc)
          (prod_support_lower _ _ _ hg0 hg1 hgout)
          (Finset.prod_nonneg (fun s _ => hg0 s)) (by positivity)
      _ ≤ _ := hpointwise
  have hn : 15015 ≤ ∏ s ∈ k.primeFactors, s := by
    rw [← Nat.cast_prod] at hbig
    exact_mod_cast hbig
  exact hn.trans (Nat.le_of_dvd (by obtain ⟨j, hj⟩ := hk; omega) (Nat.prod_primeFactors_dvd k))

private lemma many_factors_of_low_totient (k : ℕ) (hk : Odd k)
    (h : 5 * k.totient < 2 * k) : 5 ≤ k.primeFactors.card := by
  classical
  by_contra! hc
  let small : Finset ℕ := {3, 5, 7}
  let f (s : ℕ) : ℚ := 1 - (s : ℚ)⁻¹
  let g (s : ℕ) : ℚ := if s = 3 then 11 / 15 else if s = 5 then 22 / 25
    else if s = 7 then 33 / 35 else 1
  have hg0 (s : ℕ) : 0 ≤ g s := by unfold g; split_ifs <;> norm_num
  have hg1 (s : ℕ) : g s ≤ 1 := by unfold g; split_ifs <;> norm_num
  have hpoint (s : ℕ) (hs : s ∈ k.primeFactors) : (10 / 11 : ℚ) * g s ≤ f s := by
    have ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hs
    have hs2 : s ≠ 2 := by
      intro he
      rw [he] at hdvd
      exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr hdvd)
    by_cases hs11 : 11 ≤ s
    · have hn : (11 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs11
      have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 11) hn
      have hg : g s = 1 := by
        unfold g
        split_ifs <;> first | rfl | omega
      rw [hg, mul_one]
      unfold f
      linarith
    · interval_cases s <;> norm_num [f, g] at *
  have hp := Finset.prod_le_prod
    (fun s (_ : s ∈ k.primeFactors) =>
      mul_nonneg (by norm_num : (0 : ℚ) ≤ 10 / 11) (hg0 s)) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hp
  have hgsub := prod_support_lower k.primeFactors small g hg0 hg1 (by
    intro s hs
    have hn : s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 7 := by simpa [small] using hs
    simp [g, hn.1, hn.2.1, hn.2.2])
  have hsmall : (∏ s ∈ small, g s) = (11 / 15 : ℚ) * (22 / 25) * (33 / 35) := by
    norm_num [small, g, Finset.prod_insert]
  have hcount : (10 / 11 : ℚ) ^ 4 ≤ (10 / 11 : ℚ) ^ k.primeFactors.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hprod : (2 / 5 : ℚ) ≤ ∏ s ∈ k.primeFactors, f s := by
    calc
      (2 / 5 : ℚ) ≤ (10 / 11 : ℚ) ^ 4 * (∏ s ∈ small, g s) := by rw [hsmall]; norm_num
      _ ≤ (10 / 11 : ℚ) ^ k.primeFactors.card * (∏ s ∈ k.primeFactors, g s) :=
        mul_le_mul hcount hgsub (Finset.prod_nonneg (fun s _ => hg0 s)) (by positivity)
      _ ≤ _ := hp
  have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℚ) ≤ k)
  change (k : ℚ) * (2 / 5) ≤ (k : ℚ) * ∏ s ∈ k.primeFactors, (1 - (s : ℚ)⁻¹) at hmul
  rw [← Nat.totient_eq_mul_prod_factors] at hmul
  have hq : (5 : ℚ) * k.totient < 2 * k := by exact_mod_cast h
  linarith

private structure PrimeCofactor (m k r : ℕ) (q : ℤ) : Prop where
  input : Residual m k r q
  prime : r.Prime
  half_order : 16 * k ∣ r - 1
  exact_order : orderOf (2 : ZMod r) = 8 * k
  remainder : r % 512 = cofactorResidue k
  no_order_lift : ¬ ((r : ℤ) ^ 2 ∣ (2 : ℤ) ^ (8 * k) - 1)
  small_order_exclusion : ∀ s : ℕ, s.Prime → s < p m → s < r →
    orderOf (2 : ZMod s) ≠ ordCompl[s] (8 * k)

private lemma dvd_base_power (m k r : ℕ) (h : phi k = (p m : ℤ) ^ 2 * (r : ℤ)) :
    p m ∣ (2 : ℕ) ^ (8 * k) - 1 := by
  have hd : (p m : ℤ) ∣ phi k := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hpoly := Polynomial.eval_dvd (x := (2 : ℤ))
    (Polynomial.cyclotomic.dvd_X_pow_sub_one (8 * k) ℤ)
  have hZ : (p m : ℤ) ∣ (2 : ℤ) ^ (8 * k) - 1 :=
    dvd_trans hd (by simpa [phi] using hpoly)
  have hcast : (p m : ℤ) ∣ (((2 : ℕ) ^ (8 * k) - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow]
    norm_num
    exact hZ
  exact_mod_cast hcast

private lemma dvd_base_index (m : ℕ) (h : 183 ∣ m ^ 4) : 183 ∣ m := by
  have h3 := Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by decide : 3 ∣ 183) h)
  have h61 := (by decide : Nat.Prime 61).dvd_of_dvd_pow (dvd_trans (by decide : 61 ∣ 183) h)
  exact (by decide : Nat.Coprime 3 61).mul_dvd_of_dvd_of_dvd h3 h61

-- Check the next two thousand odd values of m.
def H1 : Prop :=
  ∀ m : ℕ, 121000 < m → m ≤ 125000 → Odd m →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

-- Use the fixed integer at the first remaining order index.
def H2 : Prop :=
  ∀ m : ℕ, 121000 < m → Odd m → 183 ∣ m → p m ^ 2 < (2 : ℕ) ^ 183 →
    ¬ (p m ∣ (2 : ℕ) ^ (8 * 183) - 1)

-- A smaller cofactor forces a low totient ratio and at least five prime factors.
def H3 : Prop :=
  ∀ (m k r : ℕ) (q : ℤ), 125000 < m → 183 < k → r < p m →
    5 * k.totient < 2 * k → 5 ≤ k.primeFactors.card → 5 ≤ m.primeFactors.card → 15015 ≤ k →
    PrimeCofactor m k r q → False

-- The residue condition leaves only the strictly larger cofactor case.
def H4 : Prop :=
  ∀ (m k r : ℕ) (q : ℤ), 125000 < m → 183 < k → p m < r → PrimeCofactor m k r q → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 m k r q hm hr hrk hParent
  obtain ⟨hmLarge, hmOdd, hp, hkOdd, hkLarge, ht, hkd, ho, hdual, hb, hcEq,
    hcLarge, hcBound, hf, hqEq, hqPos, hq256, hqMod⟩ := hParent
  have h : Residual m k r q :=
    ⟨hmLarge, hmOdd, hp, hkOdd, hkLarge, ht, hkd, ho, hdual, hb, hcEq,
      hcLarge, hcBound, hf, hqEq, hqPos, hq256, hqMod⟩
  have hk : 0 < k := by omega
  have hphi : phi k = (p m : ℤ) ^ 2 * (r : ℤ) := h.cyclotomic_quotient
  by_cases hmLow : m ≤ 125000
  · apply h1 m hm hmLow h.m_odd
    exact bounded_div_of_phi m k hk h.k_dvd h.m_odd h.prime h.order_two
      (h.cyclotomic_quotient ▸ dvd_mul_right _ _)
  have hmHigh : 125000 < m := by omega
  have hpow : p m ^ 2 < 2 ^ k := by
    have hb := h.order_bound
    split_ifs at hb <;> omega
  have hk183 : 183 < k := by
    by_contra! hn
    have he : k = 183 := by
      obtain ⟨a, ha⟩ := hkOdd
      omega
    subst k
    exact h2 m hm h.m_odd (dvd_base_index m h.k_dvd) hpow (dvd_base_power m 183 r hphi)
  have hresidue := cofactor_mod m k r h.m_odd h.k_odd hphi
  have hne := p_ne_r m k r h.m_odd hresidue
  have hor := cofactor_order m k r hk hr hrk hphi
  have hkr : 8 * k < r := by
    have hle := Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) hrk
    omega
  have hd : PrimeCofactor m k r q :=
    ⟨h, hr, hrk, hor, hresidue,
      cofactor_order_does_not_lift m k r hk h.prime hr hkr hne hor hphi,
      no_small_order m k r hk h.prime hr hphi⟩
  rcases lt_or_gt_of_ne hne with hlarge | hsmall
  · exact h4 m k r q hmHigh hk183 hlarge hd
  · have hratio := totient_of_small_cofactor m k r h.k_odd (by omega) hpow hsmall hphi
    have hcount := many_factors_of_low_totient k h.k_odd hratio
    have hsubset : k.primeFactors ⊆ m.primeFactors := by
      intro s hs
      have ⟨hprime, hsk, _⟩ := Nat.mem_primeFactors.mp hs
      exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_of_dvd_pow (hsk.trans h.k_dvd), by omega⟩
    have hmCount := hcount.trans (Finset.card_le_card hsubset)
    exact h3 m k r q hmHigh hk183 hsmall hratio hcount hmCount
      (index_of_many_factors k h.k_odd hcount) hd

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
