import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2_H2_R1
import Mathlib

open Erdos854

private lemma exists_crt_residue {P : ℕ} (hP : P ≠ 0) (hsq : Squarefree P) (g : ℕ → ℕ) :
    ∃ a < P, ∀ p ∈ P.primeFactors, a + g p ≡ 0 [MOD p] := by
  let S := P.primeFactors
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hco : Set.Pairwise (S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  have hprod : ∏ p ∈ S, p = P := Nat.prod_primeFactors_of_squarefree hsq
  let target : ℕ → ℕ := fun p => p - g p % p
  have hcrt := Nat.chineseRemainderOfFinset target id S (fun p hp => (hprime p hp).ne_zero) hco
  let a := hcrt.val % P
  have hPpos : 0 < P := Nat.pos_of_ne_zero hP
  refine ⟨a, Nat.mod_lt _ hPpos, fun p hp => ?_⟩
  have hp_dvd : p ∣ P := Nat.dvd_of_mem_primeFactors hp
  have ha_mod : a ≡ target p [MOD p] := by
    have h1 : a ≡ hcrt.val [MOD p] := (Nat.mod_modEq hcrt.val P).of_dvd hp_dvd
    exact h1.trans (hcrt.property p hp)
  have hgp_lt : g p % p < p := Nat.mod_lt _ (hprime p hp).pos
  have hzero : target p + g p ≡ 0 [MOD p] := by
    change (p - g p % p + g p) % p = 0
    have h2 : (p - g p % p + g p) % p = (p - g p % p + g p % p) % p := by
      simp [Nat.add_mod]
    rw [h2, Nat.sub_add_cancel hgp_lt.le, Nat.mod_self]
  exact (ha_mod.add_right (g p)).trans hzero

private lemma kthPrimorial_squarefree (k : ℕ) : Squarefree (kthPrimorial k) := by
  unfold kthPrimorial
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
    have hco : (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i).Coprime (Nat.nth Nat.Prime k) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      have hi' : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
      have hne : Nat.nth Nat.Prime i ≠ Nat.nth Nat.Prime k := by
        intro heq
        have := Nat.nth_injective Nat.infinite_setOfPred_prime heq
        exact (Finset.mem_range.mp hi).ne this
      exact (Nat.coprime_primes hi' hp).mpr hne
    exact (Nat.squarefree_mul hco).mpr ⟨ih, hp.squarefree⟩

private lemma kthPrimorial_ne_zero (k : ℕ) : kthPrimorial k ≠ 0 := by
  unfold kthPrimorial
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (Nat.prime_nth_prime i).ne_zero

private lemma mem_gaps_of_consecutive {n a b : ℕ} (hab : a < b) (hb : b < n)
    (ha_co : n.Coprime a) (hb_co : n.Coprime b)
    (hnone : ∀ c, a < c → c < b → ¬ n.Coprime c) :
    b - a ∈ Erdos235.gaps n := by
  let L := Erdos235.coprimeList n
  have hmem_iff : ∀ x, x ∈ L ↔ x < n ∧ n.Coprime x := by
    intro x
    simp [L, Erdos235.coprimeList, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
  have hsorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup _ _
    exact (List.Pairwise.and hle hnd).imp fun ⟨hle', hne⟩ => lt_of_le_of_ne hle' hne
  have haL : a ∈ L := (hmem_iff a).mpr ⟨hab.trans hb, ha_co⟩
  have hbL : b ∈ L := (hmem_iff b).mpr ⟨hb, hb_co⟩
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp haL
  obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hbL
  have hij : i < j := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hji
    · rw [hia] at hjb; omega
    · have := List.pairwise_iff_getElem.mp hsorted j i hj hi hji
      rw [hia, hjb] at this; omega
  have hsucc : j = i + 1 := by
    by_contra hne
    have hmid : i + 1 < j := by omega
    have hmid_lt : i + 1 < L.length := hmid.trans hj
    let c := L[i + 1]
    have hac : a < c := by
      have := List.pairwise_iff_getElem.mp hsorted i (i + 1) hi hmid_lt (Nat.lt_succ_self i)
      rwa [hia] at this
    have hcb : c < b := by
      have := List.pairwise_iff_getElem.mp hsorted (i + 1) j hmid_lt hj hmid
      rwa [hjb] at this
    have hc_co : n.Coprime c := ((hmem_iff c).mp (List.getElem_mem hmid_lt)).2
    exact hnone c hac hcb hc_co
  subst hsucc
  unfold Erdos235.gaps
  refine List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩
  · simp [List.length_zipWith, List.length_tail]
    dsimp only [L] at hj
    omega
  · simp only [List.getElem_zipWith, List.getElem_tail]
    rw [hia, hjb]

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R1.H2 := by
  intro k d hd g hgood hcov
  let P := kthPrimorial k
  have hP0 : P ≠ 0 := kthPrimorial_ne_zero k
  have hsq : Squarefree P := kthPrimorial_squarefree k
  obtain ⟨p1, hp1, _⟩ := hcov 1 (by omega) (by omega)
  have hP2 : 2 ≤ P := by
    have hp1' := Nat.prime_of_mem_primeFactors hp1
    exact hp1'.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) (Nat.dvd_of_mem_primeFactors hp1))
  obtain ⟨a, ha_lt, ha_crt⟩ := exists_crt_residue hP0 hsq g
  have hnot_co : ∀ x, 0 < x → x < d → ¬ P.Coprime (a + x) := by
    intro x hx hxd hco
    obtain ⟨p, hp, hgp⟩ := hcov x hx hxd
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_P : p ∣ P := Nat.dvd_of_mem_primeFactors hp
    have hp_dvd_ax : p ∣ a + x := by
      have h1 : a + g p ≡ 0 [MOD p] := ha_crt p hp
      have h2 : a + x ≡ a + g p [MOD p] := (Nat.ModEq.refl a).add (by
        change x % p = g p % p
        rw [hgp, Nat.mod_mod])
      exact Nat.dvd_of_mod_eq_zero (h2.trans h1)
    exact hp_prime.not_dvd_one (hco.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_P hp_dvd_ax)
  have ha_co : P.Coprime a := by
    by_contra hnco
    have hgt : 1 < P.gcd a := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (by
      intro h; exact hP0 (Nat.eq_zero_of_gcd_eq_zero_left h))) (Ne.symm (by
      intro h; exact hnco h))
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgt.ne'
    have hpP : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, hpd.trans (Nat.gcd_dvd_left P a), hP0⟩
    have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_right P a)
    have hpg : p ∣ g p := by
      have h1 : p ∣ a + g p := Nat.dvd_of_mod_eq_zero (ha_crt p hpP)
      exact (Nat.dvd_add_right hpa).mp h1
    have ⟨hne, _, hlt⟩ := hgood p hpP
    exact hne (Nat.eq_zero_of_dvd_of_lt hpg hlt)
  have had_co : P.Coprime (a + d) := by
    by_contra hnco
    have hgt : 1 < P.gcd (a + d) := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (by
      intro h; exact hP0 (Nat.eq_zero_of_gcd_eq_zero_left h))) (Ne.symm (by
      intro h; exact hnco h))
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgt.ne'
    have hpP : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, hpd.trans (Nat.gcd_dvd_left P (a + d)), hP0⟩
    have hpax : p ∣ a + d := hpd.trans (Nat.gcd_dvd_right P (a + d))
    have hmod : d % p = g p % p := by
      have h1 : a + g p ≡ 0 [MOD p] := ha_crt p hpP
      have h2 : a + d ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpax
      have h3 : a + d ≡ a + g p [MOD p] := h2.trans h1.symm
      exact Nat.ModEq.add_left_cancel' a h3
    have ⟨_, hne, hlt⟩ := hgood p hpP
    rw [Nat.mod_eq_of_lt hlt] at hmod
    exact hne hmod.symm
  have had_lt : a + d < P := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hself : P.Coprime P := by simpa only [heq] using had_co
      have : P = 1 := (Nat.coprime_self P).mp hself
      omega
    · by_cases ha1 : a = P - 1
      · apply hnot_co 2 (by omega) hd
        rw [ha1, show P - 1 + 2 = 1 + P by omega]
        exact (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left P)).symm
      · have hx_pos : 0 < P - a - 1 := by omega
        have hx_lt : P - a - 1 < d := by omega
        apply hnot_co (P - a - 1) hx_pos hx_lt
        rw [show a + (P - a - 1) = P - 1 by omega]
        have hco : P.Coprime (P - 1) := by
          have : P - 1 + 1 = P := by omega
          exact (Nat.coprime_self_sub_right (by omega : 1 ≤ P)).mpr (Nat.coprime_one_right P)
        exact hco
  have hmem : (a + d) - a ∈ Erdos235.gaps P := by
    refine mem_gaps_of_consecutive (by omega) had_lt ha_co had_co ?_
    intro c hac hcb
    have h := hnot_co (c - a) (by omega) (by omega)
    rwa [Nat.add_sub_of_le hac.le] at h
  rw [Nat.add_sub_cancel_left] at hmem
  exact List.mem_toFinset.mpr hmem
