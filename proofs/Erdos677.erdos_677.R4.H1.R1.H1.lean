import OMAReductions.R_Erdos677_erdos_677_R4_H1_R1

/-!
# Proof of Erdos677.erdos_677.R4.H1.R1.H1

Proves that `Finset.lcmInterval m k ≠ Finset.lcmInterval n k` for all `m ≤ 300`, `0 < k`,
`k ≠ 8`, and `m ≥ n + k`.

* `k = 1`: `lcmInterval m 1 = m + 1 > n + 1 = lcmInterval n 1`.
* `k = 2`: `lcmInterval m 2 = (m + 1) * (m + 2)` since consecutive naturals are coprime,
  strictly exceeding `(n + 1) * (n + 2) ≥ lcmInterval n 2`.
* `k ≥ 3`: Every prime power `p ^ e` dividing some `x ∈ (m, m + k]` divides `lcmInterval m k`,
  and if `(n + k) / p ^ e = n / p ^ e` then no `y ∈ (n, n + k]` is divisible by `p ^ e`,
  ruling out `lcmInterval m k = lcmInterval n k`.
  - For each `1 ≤ m ≤ 300`, a verified witness `(j, p, e)` satisfies `p` prime, `m < p ^ e`,
    and `p ^ e ∣ m + j`, settling all `k ≥ j` at once (since `n + k ≤ m < p ^ e`).
  - Only `327` pairs `(m, k)` with `3 ≤ k < j_m`, `k ≠ 8`, `k ≤ m` remain;
    each is settled for all `n ≤ m - k` by a tiny verified list of prime-power witnesses
    checked in the kernel.
-/

namespace Erdos677H1Small

open Finset

private lemma gcd_lcm_eq_nat_lcm (a b : ℕ) : GCDMonoid.lcm a b = Nat.lcm a b :=
  Nat.dvd_antisymm
    (lcm_dvd (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b))
    (Nat.lcm_dvd (dvd_lcm_left a b) (dvd_lcm_right a b))

private lemma lcm_ne_zero {α : Type*} (s : Finset α) (f : α → ℕ)
    (hpos : ∀ a ∈ s, f a ≠ 0) : s.lcm f ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.lcm_insert, gcd_lcm_eq_nat_lcm]
    exact Nat.lcm_ne_zero (hpos a (Finset.mem_insert_self a s))
      (ih (fun b hb => hpos b (Finset.mem_insert_of_mem hb)))

private lemma prime_pow_dvd_lcm_iff {α : Type*} (s : Finset α) (f : α → ℕ)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpos : ∀ a ∈ s, f a ≠ 0) :
    p ^ e ∣ s.lcm f ↔ ∃ a ∈ s, p ^ e ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hgt : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hpos a (Finset.mem_insert_self a s)
    have htail : ∀ b ∈ s, f b ≠ 0 := fun b hb => hpos b (Finset.mem_insert_of_mem hb)
    have hslcm_ne : s.lcm f ≠ 0 := lcm_ne_zero s f htail
    rw [Finset.lcm_insert, gcd_lcm_eq_nat_lcm]
    change p ^ e ∣ Nat.lcm (f a) (s.lcm f) ↔ ∃ b ∈ insert a s, p ^ e ∣ f b
    constructor
    · intro hdvd
      have hlcm_ne : Nat.lcm (f a) (s.lcm f) ≠ 0 := Nat.lcm_ne_zero hfa hslcm_ne
      have he_le : e ≤ (Nat.lcm (f a) (s.lcm f)).factorization p :=
        (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hdvd
      rw [Nat.factorization_lcm hfa hslcm_ne, Finsupp.sup_apply] at he_le
      rcases le_max_iff.mp he_le with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization hfa).mpr h1⟩
      · have hs' : p ^ e ∣ s.lcm f := (hp.pow_dvd_iff_le_factorization hslcm_ne).mpr h2
        obtain ⟨b, hb, hpb⟩ := (ih htail).mp hs'
        exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩
    · rintro ⟨b, hb, hpb⟩
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · exact dvd_trans hpb (Nat.dvd_lcm_left _ _)
      · exact dvd_trans ((ih htail).mpr ⟨b, hbt, hpb⟩) (Nat.dvd_lcm_right _ _)

private lemma ne_of_pp_witness {m n k j p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hdvd : p ^ e ∣ m + j)
    (hdiv : (n + k) / p ^ e = n / p ^ e) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hm_dvd : p ^ e ∣ Finset.lcmInterval m k := by
    change p ^ e ∣ (Finset.Ioc m (m + k)).lcm id
    refine (prime_pow_dvd_lcm_iff _ _ hp he (fun x hx => by
      have hx1 : m < x := (Finset.mem_Ioc.mp hx).1
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le m) hx1))).mpr ?_
    exact ⟨m + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hdvd⟩
  rw [heq] at hm_dvd
  change p ^ e ∣ (Finset.Ioc n (n + k)).lcm id at hm_dvd
  obtain ⟨y, hy, hpy⟩ := (prime_pow_dvd_lcm_iff _ _ hp he (fun x hx => by
    have hx1 : n < x := (Finset.mem_Ioc.mp hx).1
    exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n) hx1))).mp hm_dvd
  obtain ⟨hy1, hy2⟩ := Finset.mem_Ioc.mp hy
  obtain ⟨c, rfl⟩ := hpy
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  have h1 : n / p ^ e < c := by
    rw [Nat.div_lt_iff_lt_mul hpos]; linarith [hy1, mul_comm c (p ^ e)]
  have h2 : c ≤ (n + k) / p ^ e := by
    rw [Nat.le_div_iff_mul_le hpos]; linarith [hy2, mul_comm c (p ^ e)]
  omega

private lemma ne_of_step {m n k j p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hmnk : n + k ≤ m) (hgt : m < p ^ e) (hdvd : p ^ e ∣ m + j) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  apply ne_of_pp_witness hp he hj1 hjk hdvd
  have h1 : (n + k) / p ^ e = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : n / p ^ e = 0 := Nat.div_eq_of_lt (by omega)
  rw [h1, h2]

private lemma lcmInterval_one (n : ℕ) : Finset.lcmInterval n 1 = n + 1 := by
  have hs : Finset.Ioc n (n + 1) = {n + 1} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  simp [Finset.lcmInterval, hs]

private lemma lcmInterval_two (n : ℕ) : Finset.lcmInterval n 2 = (n + 1) * (n + 2) := by
  have hs : Finset.Ioc n (n + 2) = {n + 1, n + 2} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hcop : Nat.Coprime (n + 1) (n + 2) := by
    simpa [Nat.add_assoc] using (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n + 1)))
  have hlcm : Nat.lcm (n + 1) (n + 2) = (n + 1) * (n + 2) := by
    rw [Nat.Coprime.lcm_eq_mul hcop]
  have hnorm : ∀ a : ℕ, normalize a = a := fun a =>
    Nat.dvd_antisymm (associated_normalize a).symm.dvd (associated_normalize a).dvd
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, Finset.lcm_singleton, id_eq,
    gcd_lcm_eq_nat_lcm, hnorm]
  exact hlcm

private def noDivFrom (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDivFrom p (d + 1) fuel

private lemma noDivFrom_sound (p : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → p < (d + fuel) * (d + fuel) → noDivFrom p d fuel = true →
      ∀ x : ℕ, d ≤ x → x * x ≤ p → ¬ (x ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt _ x hx1 hx2 _
    have hmul : d * d ≤ x * x := Nat.mul_le_mul hx1 hx1
    simp only [Nat.add_zero] at hlt
    omega
  | succ fuel ih =>
    intro d hd hlt hnd x hx1 hx2 hdvd
    simp only [noDivFrom] at hnd
    by_cases h1 : d * d > p
    · have : d * d ≤ x * x := Nat.mul_le_mul hx1 hx1
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : (p % d == 0) = true
      · rw [if_pos h2] at hnd; cases hnd
      · rw [if_neg h2] at hnd
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · exact h2 (by simpa [beq_iff_eq] using Nat.mod_eq_zero_of_dvd hdvd)
        · have hlt' : p < (d + 1 + fuel) * (d + 1 + fuel) := by
            have : d + 1 + fuel = d + (fuel + 1) := by omega
            rw [this]; exact hlt
          exact ih (d + 1) (by omega) hlt' hnd x (by omega) hx2 hdvd

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && noDivFrom p 2 p

private lemma prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp2, hnd⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨hp2, fun m hmlt hdvd => ?_⟩
  by_contra hm1
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · simp at hdvd; omega
    · exact (hm1 rfl).elim
    · omega
  have hq : p = m * (p / m) := (Nat.mul_div_cancel' hdvd).symm
  have hmin : min m (p / m) * min m (p / m) ≤ p := by
    have hle1 : min m (p / m) ≤ m := min_le_left _ _
    have hle2 : min m (p / m) ≤ p / m := min_le_right _ _
    calc min m (p / m) * min m (p / m) ≤ m * (p / m) := Nat.mul_le_mul hle1 hle2
      _ = p := hq.symm
  have hq2 : 2 ≤ p / m := by
    rcases Nat.eq_zero_or_pos (p / m) with hz | hpos
    · rw [hz, mul_zero] at hq; omega
    · rcases eq_or_lt_of_le (show 1 ≤ p / m by omega) with h1 | hgt
      · rw [← h1, mul_one] at hq; omega
      · omega
  have hmin2 : 2 ≤ min m (p / m) := le_min hm2 hq2
  have hmindvd : min m (p / m) ∣ p := by
    rcases min_cases m (p / m) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; exact hdvd
    · rw [he]; exact ⟨m, by rw [mul_comm]; exact hq⟩
  have hlt : p < (2 + p) * (2 + p) := by nlinarith
  exact noDivFrom_sound p p 2 (by omega) hlt hnd (min m (p / m)) hmin2 hmin hmindvd

private def stepTbl : List (ℕ × ℕ × ℕ) := [
  (1,2,1), (1,3,1), (1,2,2), (1,5,1), (2,7,1), (1,7,1), (1,2,3), (1,3,2), (2,11,1), (1,11,1), (2,13,1), (1,13,1), (3,2,4), (2,2,4), (1,2,4),
  (1,17,1), (2,19,1), (1,19,1), (4,23,1), (3,23,1), (2,23,1), (1,23,1), (2,5,2), (1,5,2), (2,3,3), (1,3,3), (2,29,1), (1,29,1), (2,31,1), (1,31,1),
  (1,2,5), (5,37,1), (4,37,1), (3,37,1), (2,37,1), (1,37,1), (4,41,1), (3,41,1), (2,41,1), (1,41,1), (2,43,1), (1,43,1), (4,47,1), (3,47,1), (2,47,1),
  (1,47,1), (2,7,2), (1,7,2), (4,53,1), (3,53,1), (2,53,1), (1,53,1), (6,59,1), (5,59,1), (4,59,1), (3,59,1), (2,59,1), (1,59,1), (2,61,1), (1,61,1),
  (3,2,6), (2,2,6), (1,2,6), (3,67,1), (2,67,1), (1,67,1), (4,71,1), (3,71,1), (2,71,1), (1,71,1), (2,73,1), (1,73,1), (6,79,1), (5,79,1), (4,79,1),
  (3,79,1), (2,79,1), (1,79,1), (2,3,4), (1,3,4), (2,83,1), (1,83,1), (6,89,1), (5,89,1), (4,89,1), (3,89,1), (2,89,1), (1,89,1), (8,97,1), (7,97,1),
  (6,97,1), (5,97,1), (4,97,1), (3,97,1), (2,97,1), (1,97,1), (4,101,1), (3,101,1), (2,101,1), (1,101,1), (2,103,1), (1,103,1), (4,107,1), (3,107,1), (2,107,1),
  (1,107,1), (2,109,1), (1,109,1), (4,113,1), (3,113,1), (2,113,1), (1,113,1), (8,11,2), (7,11,2), (6,11,2), (5,11,2), (4,11,2), (3,11,2), (2,11,2), (1,11,2),
  (4,5,3), (3,5,3), (2,5,3), (1,5,3), (2,127,1), (1,127,1), (1,2,7), (3,131,1), (2,131,1), (1,131,1), (6,137,1), (5,137,1), (4,137,1), (3,137,1), (2,137,1),
  (1,137,1), (2,139,1), (1,139,1), (10,149,1), (9,149,1), (8,149,1), (7,149,1), (6,149,1), (5,149,1), (4,149,1), (3,149,1), (2,149,1), (1,149,1), (2,151,1), (1,151,1),
  (6,157,1), (5,157,1), (4,157,1), (3,157,1), (2,157,1), (1,157,1), (6,163,1), (5,163,1), (4,163,1), (3,163,1), (2,163,1), (1,163,1), (4,167,1), (3,167,1), (2,167,1),
  (1,167,1), (2,13,2), (1,13,2), (4,173,1), (3,173,1), (2,173,1), (1,173,1), (6,179,1), (5,179,1), (4,179,1), (3,179,1), (2,179,1), (1,179,1), (2,181,1), (1,181,1),
  (10,191,1), (9,191,1), (8,191,1), (7,191,1), (6,191,1), (5,191,1), (4,191,1), (3,191,1), (2,191,1), (1,191,1), (2,193,1), (1,193,1), (4,197,1), (3,197,1), (2,197,1),
  (1,197,1), (2,199,1), (1,199,1), (12,211,1), (11,211,1), (10,211,1), (9,211,1), (8,211,1), (7,211,1), (6,211,1), (5,211,1), (4,211,1), (3,211,1), (2,211,1), (1,211,1),
  (12,223,1), (11,223,1), (10,223,1), (9,223,1), (8,223,1), (7,223,1), (6,223,1), (5,223,1), (4,223,1), (3,223,1), (2,223,1), (1,223,1), (4,227,1), (3,227,1), (2,227,1),
  (1,227,1), (2,229,1), (1,229,1), (4,233,1), (3,233,1), (2,233,1), (1,233,1), (6,239,1), (5,239,1), (4,239,1), (3,239,1), (2,239,1), (1,239,1), (2,241,1), (1,241,1),
  (2,3,5), (1,3,5), (8,251,1), (7,251,1), (6,251,1), (5,251,1), (4,251,1), (3,251,1), (2,251,1), (1,251,1), (5,2,8), (4,2,8), (3,2,8), (2,2,8), (1,2,8),
  (1,257,1), (6,263,1), (5,263,1), (4,263,1), (3,263,1), (2,263,1), (1,263,1), (6,269,1), (5,269,1), (4,269,1), (3,269,1), (2,269,1), (1,269,1), (2,271,1), (1,271,1),
  (6,277,1), (5,277,1), (4,277,1), (3,277,1), (2,277,1), (1,277,1), (4,281,1), (3,281,1), (2,281,1), (1,281,1), (2,283,1), (1,283,1), (6,17,2), (5,17,2), (4,17,2),
  (3,17,2), (2,17,2), (1,17,2), (4,293,1), (3,293,1), (2,293,1), (1,293,1), (14,307,1), (13,307,1), (12,307,1), (11,307,1), (10,307,1), (9,307,1), (8,307,1), (7,307,1)
]

private def mkTbl : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (19,3,[(3,11,1),(2,7,1)]),
  (32,3,[(2,17,1),(1,11,1)]),
  (32,4,[(2,17,1),(1,11,1)]),
  (33,3,[(1,17,1),(2,7,1)]),
  (37,3,[(1,19,1),(2,13,1)]),
  (43,3,[(3,23,1),(2,3,2)]),
  (49,3,[(1,5,2),(2,17,1)]),
  (53,3,[(1,3,3),(2,11,1)]),
  (53,4,[(1,3,3),(2,11,1)]),
  (53,5,[(1,3,3),(2,11,1)]),
  (54,3,[(3,19,1),(1,11,1)]),
  (54,4,[(4,29,1),(1,11,1)]),
  (55,3,[(3,29,1),(1,2,3)]),
  (67,3,[(2,23,1),(1,17,1)]),
  (73,3,[(1,37,1),(2,5,2)]),
  (73,4,[(1,37,1),(2,5,2)]),
  (73,5,[(1,37,1),(2,5,2)]),
  (74,3,[(1,5,2),(2,19,1)]),
  (74,4,[(1,5,2),(2,19,1)]),
  (75,3,[(1,19,1),(2,11,1),(3,13,1)]),
  (83,3,[(3,43,1),(2,17,1)]),
  (83,4,[(3,43,1),(2,17,1)]),
  (83,5,[(3,43,1),(2,17,1)]),
  (84,3,[(2,43,1),(1,17,1)]),
  (84,4,[(2,43,1),(1,17,1)]),
  (85,3,[(1,43,1),(2,29,1)]),
  (89,3,[(3,23,1),(2,13,1)]),
  (89,4,[(4,31,1),(3,23,1)]),
  (89,5,[(5,47,1),(2,13,1)]),
  (89,6,[(5,47,1),(4,31,1)]),
  (89,7,[(5,47,1),(4,31,1)]),
  (90,3,[(3,31,1),(1,13,1)]),
  (90,4,[(4,47,1),(1,13,1)]),
  (90,5,[(4,47,1),(1,13,1)]),
  (90,6,[(4,47,1),(3,31,1)]),
  (91,3,[(3,47,1),(2,31,1)]),
  (91,4,[(3,47,1),(2,31,1)]),
  (91,5,[(3,47,1),(2,31,1)]),
  (92,3,[(2,47,1),(1,31,1)]),
  (92,4,[(2,47,1),(1,31,1)]),
  (93,3,[(1,47,1),(2,19,1)]),
  (97,3,[(1,7,2),(2,3,2)]),
  (103,3,[(3,53,1),(1,2,3)]),
  (109,3,[(2,37,1),(1,11,1)]),
  (113,3,[(3,29,1),(2,23,1)]),
  (113,4,[(3,29,1),(2,23,1)]),
  (113,5,[(5,59,1),(2,23,1)]),
  (113,6,[(5,59,1),(2,23,1)]),
  (113,7,[(5,59,1),(2,23,1)]),
  (114,3,[(2,29,1),(1,23,1)]),
  (114,4,[(4,59,1),(1,23,1)]),
  (114,5,[(4,59,1),(1,23,1)]),
  (114,6,[(4,59,1),(1,23,1)]),
  (115,3,[(3,59,1),(2,3,2)]),
  (115,4,[(3,59,1),(2,3,2)]),
  (115,5,[(3,59,1),(2,13,1)]),
  (116,3,[(2,59,1),(1,3,2)]),
  (116,4,[(2,59,1),(1,3,2)]),
  (117,3,[(1,59,1),(2,7,1)]),
  (121,3,[(1,61,1),(2,41,1)]),
  (131,3,[(3,67,1),(2,7,1)]),
  (131,4,[(3,67,1),(2,19,1)]),
  (131,5,[(3,67,1),(2,19,1)]),
  (132,3,[(2,67,1),(1,7,1)]),
  (132,4,[(2,67,1),(1,19,1)]),
  (133,3,[(1,67,1),(2,3,3)]),
  (139,3,[(3,71,1),(2,47,1)]),
  (139,4,[(3,71,1),(2,47,1)]),
  (139,5,[(3,71,1),(2,47,1)]),
  (139,6,[(3,71,1),(2,47,1)]),
  (139,7,[(3,71,1),(2,47,1)]),
  (139,9,[(3,71,1),(2,47,1)]),
  (140,3,[(2,71,1),(1,47,1)]),
  (140,4,[(2,71,1),(1,47,1)]),
  (140,5,[(2,71,1),(1,47,1)]),
  (140,6,[(2,71,1),(1,47,1)]),
  (140,7,[(2,71,1),(1,47,1)]),
  (141,3,[(1,71,1),(2,11,1)]),
  (141,4,[(1,71,1),(2,11,1)]),
  (141,5,[(1,71,1),(2,11,1)]),
  (141,6,[(1,71,1),(2,13,1)]),
  (141,7,[(1,71,1),(3,2,4)]),
  (142,3,[(3,29,1),(2,2,4)]),
  (142,4,[(4,73,1),(1,11,1)]),
  (142,5,[(4,73,1),(1,13,1)]),
  (142,6,[(4,73,1),(2,2,4)]),
  (143,3,[(3,73,1),(1,2,4)]),
  (143,4,[(3,73,1),(1,2,4)]),
  (143,5,[(3,73,1),(1,2,4)]),
  (144,3,[(2,73,1),(1,29,1)]),
  (144,4,[(2,73,1),(1,29,1)]),
  (145,3,[(1,73,1),(2,7,2)]),
  (151,3,[(1,19,1),(2,17,1),(1,2,3)]),
  (151,4,[(4,31,1),(2,17,1),(1,19,1)]),
  (151,5,[(4,31,1),(2,17,1),(1,19,1)]),
  (152,3,[(3,31,1),(1,17,1)]),
  (152,4,[(3,31,1),(1,17,1),(1,3,2)]),
  (153,3,[(2,31,1),(1,11,1),(1,7,1)]),
  (157,3,[(1,79,1),(2,53,1)]),
  (157,4,[(1,79,1),(2,53,1)]),
  (157,5,[(1,79,1),(2,53,1)]),
  (158,3,[(1,53,1),(2,2,5)]),
  (158,4,[(4,3,4),(1,53,1)]),
  (159,3,[(3,3,4),(1,2,5)]),
  (163,3,[(3,83,1),(2,11,1)]),
  (169,3,[(3,43,1),(2,19,1)]),
  (173,3,[(1,29,1),(2,5,2)]),
  (173,4,[(4,59,1),(2,5,2)]),
  (173,5,[(5,89,1),(2,5,2)]),
  (174,3,[(3,59,1),(1,5,2)]),
  (174,4,[(4,89,1),(1,5,2)]),
  (175,3,[(3,89,1),(1,2,4)]),
  (181,3,[(2,61,1),(1,13,1)]),
  (181,4,[(2,61,1),(1,13,1)]),
  (181,5,[(2,61,1),(3,23,1)]),
  (181,6,[(2,61,1),(3,23,1)]),
  (181,7,[(2,61,1),(3,23,1)]),
  (181,9,[(2,61,1),(4,37,1)]),
  (182,3,[(1,61,1),(2,23,1)]),
  (182,4,[(1,61,1),(2,23,1)]),
  (182,5,[(1,61,1),(2,23,1)]),
  (182,6,[(1,61,1),(2,23,1)]),
  (182,7,[(1,61,1),(2,23,1)]),
  (183,3,[(2,37,1),(1,23,1)]),
  (183,4,[(2,37,1),(1,23,1)]),
  (183,5,[(5,47,1),(2,37,1)]),
  (183,6,[(5,47,1),(2,37,1)]),
  (183,7,[(5,47,1),(2,37,1)]),
  (184,3,[(1,37,1),(2,31,1)]),
  (184,4,[(4,47,1),(1,37,1)]),
  (184,5,[(4,47,1),(1,37,1)]),
  (184,6,[(4,47,1),(1,37,1)]),
  (185,3,[(3,47,1),(2,17,1)]),
  (185,4,[(3,47,1),(2,17,1)]),
  (185,5,[(3,47,1),(4,3,3)]),
  (186,3,[(2,47,1),(1,17,1)]),
  (186,4,[(2,47,1),(1,17,1)]),
  (187,3,[(1,47,1),(2,3,3)]),
  (193,3,[(1,97,1),(2,13,1)]),
  (199,3,[(3,101,1),(1,2,3)]),
  (199,4,[(3,101,1),(2,67,1)]),
  (199,5,[(3,101,1),(2,67,1)]),
  (199,6,[(3,101,1),(2,67,1)]),
  (199,7,[(3,101,1),(2,67,1)]),
  (199,9,[(3,101,1),(2,67,1)]),
  (199,10,[(3,101,1),(2,67,1)]),
  (199,11,[(3,101,1),(2,67,1)]),
  (200,3,[(2,101,1),(1,67,1)]),
  (200,4,[(2,101,1),(1,67,1)]),
  (200,5,[(2,101,1),(1,67,1)]),
  (200,6,[(2,101,1),(1,67,1)]),
  (200,7,[(2,101,1),(1,67,1)]),
  (200,9,[(2,101,1),(1,67,1)]),
  (200,10,[(2,101,1),(1,67,1)]),
  (201,3,[(1,101,1),(2,7,1)]),
  (201,4,[(1,101,1),(2,29,1)]),
  (201,5,[(1,101,1),(2,29,1)]),
  (201,6,[(1,101,1),(2,29,1)]),
  (201,7,[(1,101,1),(2,29,1)]),
  (201,9,[(1,101,1),(2,29,1)]),
  (202,3,[(3,41,1),(1,29,1)]),
  (202,4,[(4,103,1),(1,29,1)]),
  (202,5,[(4,103,1),(1,29,1)]),
  (202,6,[(4,103,1),(1,29,1)]),
  (202,7,[(4,103,1),(1,29,1)]),
  (203,3,[(3,103,1),(2,41,1)]),
  (203,4,[(3,103,1),(2,41,1)]),
  (203,5,[(3,103,1),(2,41,1)]),
  (203,6,[(3,103,1),(2,41,1)]),
  (203,7,[(3,103,1),(2,41,1)]),
  (204,3,[(2,103,1),(1,41,1)]),
  (204,4,[(2,103,1),(1,41,1)]),
  (204,5,[(2,103,1),(1,41,1)]),
  (204,6,[(2,103,1),(1,41,1)]),
  (205,3,[(1,103,1),(2,3,2)]),
  (205,4,[(1,103,1),(2,3,2)]),
  (205,5,[(1,103,1),(2,23,1)]),
  (206,3,[(1,23,1),(3,19,1),(1,3,2)]),
  (206,4,[(1,23,1),(3,19,1),(3,11,1)]),
  (207,3,[(2,19,1),(1,2,4),(1,13,1)]),
  (211,3,[(3,107,1),(2,71,1)]),
  (211,4,[(3,107,1),(2,71,1)]),
  (211,5,[(3,107,1),(2,71,1)]),
  (211,6,[(3,107,1),(2,71,1)]),
  (211,7,[(3,107,1),(2,71,1)]),
  (211,9,[(3,107,1),(2,71,1)]),
  (211,10,[(3,107,1),(2,71,1)]),
  (211,11,[(3,107,1),(2,71,1)]),
  (212,3,[(2,107,1),(1,71,1)]),
  (212,4,[(2,107,1),(1,71,1)]),
  (212,5,[(2,107,1),(1,71,1)]),
  (212,6,[(2,107,1),(1,71,1)]),
  (212,7,[(2,107,1),(1,71,1)]),
  (212,9,[(2,107,1),(1,71,1)]),
  (212,10,[(2,107,1),(1,71,1)]),
  (213,3,[(1,107,1),(2,43,1)]),
  (213,4,[(1,107,1),(2,43,1)]),
  (213,5,[(1,107,1),(2,43,1)]),
  (213,6,[(1,107,1),(2,43,1)]),
  (213,7,[(1,107,1),(2,43,1)]),
  (213,9,[(1,107,1),(2,43,1)]),
  (214,3,[(1,43,1),(2,3,3)]),
  (214,4,[(4,109,1),(1,43,1)]),
  (214,5,[(4,109,1),(1,43,1)]),
  (214,6,[(4,109,1),(1,43,1)]),
  (214,7,[(4,109,1),(1,43,1)]),
  (215,3,[(3,109,1),(1,2,3)]),
  (215,4,[(3,109,1),(2,31,1)]),
  (215,5,[(3,109,1),(2,31,1)]),
  (215,6,[(3,109,1),(2,31,1)]),
  (215,7,[(3,109,1),(2,31,1)]),
  (216,3,[(2,109,1),(1,7,1)]),
  (216,4,[(2,109,1),(1,31,1)]),
  (216,5,[(2,109,1),(1,31,1)]),
  (216,6,[(2,109,1),(1,31,1)]),
  (217,3,[(1,109,1),(2,73,1)]),
  (217,4,[(1,109,1),(2,73,1)]),
  (217,5,[(1,109,1),(2,73,1)]),
  (218,3,[(1,73,1),(2,11,1)]),
  (218,4,[(1,73,1),(3,17,1)]),
  (219,3,[(3,37,1),(2,13,1),(1,2,2)]),
  (223,3,[(3,113,1),(1,2,5)]),
  (229,3,[(3,29,1),(1,23,1),(2,7,1)]),
  (233,3,[(3,59,1),(2,47,1)]),
  (233,4,[(4,79,1),(2,47,1)]),
  (233,5,[(4,79,1),(2,47,1)]),
  (234,3,[(3,79,1),(1,47,1)]),
  (234,4,[(3,79,1),(1,47,1)]),
  (235,3,[(2,79,1),(1,59,1)]),
  (243,3,[(1,61,1),(2,7,2)]),
  (243,4,[(1,61,1),(2,7,2)]),
  (243,5,[(1,61,1),(2,7,2)]),
  (243,6,[(6,83,1),(1,61,1)]),
  (243,7,[(7,5,3),(2,7,2)]),
  (244,3,[(1,7,2),(2,41,1)]),
  (244,4,[(1,7,2),(2,41,1)]),
  (244,5,[(5,83,1),(1,7,2)]),
  (244,6,[(6,5,3),(1,7,2)]),
  (245,3,[(1,41,1),(2,19,1)]),
  (245,4,[(4,83,1),(2,19,1)]),
  (245,5,[(5,5,3),(2,13,1)]),
  (246,3,[(3,83,1),(1,13,1)]),
  (246,4,[(4,5,3),(1,13,1)]),
  (247,3,[(3,5,3),(1,2,3)]),
  (251,3,[(3,127,1),(2,11,1)]),
  (251,4,[(3,127,1),(2,11,1)]),
  (252,3,[(2,127,1),(1,11,1)]),
  (257,3,[(1,43,1),(2,37,1)]),
  (257,4,[(1,43,1),(2,37,1)]),
  (257,5,[(5,131,1),(2,37,1)]),
  (258,3,[(1,37,1),(3,29,1)]),
  (258,4,[(4,131,1),(1,37,1)]),
  (259,3,[(3,131,1),(2,3,2)]),
  (263,3,[(2,53,1),(3,19,1)]),
  (263,4,[(4,89,1),(2,53,1)]),
  (263,5,[(4,89,1),(2,53,1)]),
  (264,3,[(3,89,1),(1,53,1)]),
  (264,4,[(3,89,1),(1,53,1)]),
  (265,3,[(2,89,1),(1,19,1)]),
  (271,3,[(3,137,1),(1,2,4)]),
  (271,4,[(3,137,1),(1,2,4)]),
  (271,5,[(3,137,1),(1,2,4)]),
  (272,3,[(2,137,1),(1,7,1)]),
  (272,4,[(2,137,1),(1,13,1)]),
  (273,3,[(1,137,1),(2,5,2)]),
  (277,3,[(1,139,1),(2,3,2)]),
  (283,3,[(1,71,1),(2,19,1)]),
  (283,4,[(1,71,1),(2,19,1)]),
  (283,5,[(1,71,1),(4,41,1)]),
  (284,3,[(3,41,1),(1,19,1),(2,11,1)]),
  (284,4,[(3,41,1),(4,2,5)]),
  (285,3,[(2,41,1),(3,2,5)]),
  (289,3,[(2,97,1),(1,29,1)]),
  (293,3,[(2,59,1),(1,7,2)]),
  (293,4,[(2,59,1),(1,7,2)]),
  (293,5,[(5,149,1),(2,59,1)]),
  (293,6,[(5,149,1),(2,59,1)]),
  (293,7,[(5,149,1),(2,59,1)]),
  (293,9,[(5,149,1),(2,59,1)]),
  (293,10,[(5,149,1),(2,59,1)]),
  (293,11,[(5,149,1),(2,59,1)]),
  (293,12,[(5,149,1),(2,59,1)]),
  (293,13,[(5,149,1),(2,59,1)]),
  (294,3,[(1,59,1),(2,37,1)]),
  (294,4,[(4,149,1),(1,59,1)]),
  (294,5,[(4,149,1),(1,59,1)]),
  (294,6,[(4,149,1),(1,59,1)]),
  (294,7,[(4,149,1),(1,59,1)]),
  (294,9,[(4,149,1),(1,59,1)]),
  (294,10,[(4,149,1),(1,59,1)]),
  (294,11,[(4,149,1),(1,59,1)]),
  (294,12,[(4,149,1),(1,59,1)]),
  (295,3,[(3,149,1),(1,2,3)]),
  (295,4,[(3,149,1),(2,3,3)]),
  (295,5,[(3,149,1),(2,3,3)]),
  (295,6,[(3,149,1),(2,3,3)]),
  (295,7,[(3,149,1),(2,3,3)]),
  (295,9,[(3,149,1),(2,3,3)]),
  (295,10,[(3,149,1),(2,3,3)]),
  (295,11,[(3,149,1),(2,3,3)]),
  (296,3,[(2,149,1),(1,3,3)]),
  (296,4,[(2,149,1),(1,3,3)]),
  (296,5,[(2,149,1),(1,3,3)]),
  (296,6,[(2,149,1),(1,3,3)]),
  (296,7,[(2,149,1),(1,3,3)]),
  (296,9,[(2,149,1),(1,3,3)]),
  (296,10,[(2,149,1),(1,3,3)]),
  (297,3,[(1,149,1),(2,13,1)]),
  (297,4,[(1,149,1),(2,13,1)]),
  (297,5,[(1,149,1),(2,13,1)]),
  (297,6,[(1,149,1),(2,13,1)]),
  (297,7,[(1,149,1),(2,23,1)]),
  (297,9,[(1,149,1),(2,23,1)]),
  (298,3,[(3,43,1),(1,23,1)]),
  (298,4,[(4,151,1),(1,13,1)]),
  (298,5,[(4,151,1),(1,13,1)]),
  (298,6,[(4,151,1),(1,23,1)]),
  (298,7,[(4,151,1),(1,23,1)]),
  (299,3,[(3,151,1),(2,7,1)]),
  (299,4,[(3,151,1),(2,43,1)]),
  (299,5,[(3,151,1),(2,43,1)]),
  (299,6,[(3,151,1),(2,43,1)]),
  (299,7,[(3,151,1),(2,43,1)]),
  (300,3,[(2,151,1),(1,7,1)]),
  (300,4,[(2,151,1),(1,43,1)]),
  (300,5,[(2,151,1),(1,43,1)]),
  (300,6,[(2,151,1),(1,43,1)])
]

private def checkStepEntry (m : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let (j, p, e) := w
  decide (1 ≤ j) && isPrimeB p && decide (1 ≤ e) && decide (m < p ^ e) && ((m + j) % (p ^ e) == 0)

private def checkQ (m k : ℕ) (q : ℕ × ℕ × ℕ) : Bool :=
  let (j, p, e) := q
  decide (1 ≤ j) && decide (j ≤ k) && isPrimeB p && decide (1 ≤ e) && ((m + j) % (p ^ e) == 0)

private def checkMK (m k : ℕ) (qs : List (ℕ × ℕ × ℕ)) : Bool :=
  qs.all (checkQ m k) &&
  (List.range (m - k + 1)).all (fun n =>
    qs.any (fun q => (n + k) / (q.2.1 ^ q.2.2) == n / (q.2.1 ^ q.2.2)))

private def checkStepsAux : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | m, w :: ws => checkStepEntry m w && checkStepsAux (m + 1) ws

private lemma checkStepsAux_sound :
    ∀ (m₀ : ℕ) (ws : List (ℕ × ℕ × ℕ)), checkStepsAux m₀ ws = true →
      ∀ i (hi : i < ws.length), checkStepEntry (m₀ + i) (ws[i]'hi) = true := by
  intro m₀ ws
  induction ws generalizing m₀ with
  | nil => intro _ i hi; simp at hi
  | cons w ws ih =>
    intro h i hi
    simp only [checkStepsAux, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hi' : i < ws.length := by simpa using hi
      have hres := ih (m₀ + 1) h.2 i hi'
      have heq : m₀ + (i + 1) = m₀ + 1 + i := by omega
      simpa [heq] using hres

private def checkSteps : Bool :=
  (stepTbl.length == 300) && checkStepsAux 1 stepTbl

private def checkMKGoK (m upper : ℕ) (k : ℕ) (cur : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) :
    Option (List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) :=
  if k > upper then some cur
  else if k == 8 then checkMKGoK m upper (k + 1) cur
  else
    match cur with
    | [] => none
    | (m', k', qs) :: rest =>
      if m' == m && k' == k && checkMK m k qs then checkMKGoK m upper (k + 1) rest else none
termination_by upper + 1 - k

private def checkMKCover : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | tbl, m, w :: ws =>
    match checkMKGoK m (min (w.1 - 1) m) 3 tbl with
    | none => false
    | some tbl' => checkMKCover tbl' (m + 1) ws

private lemma checkMKGoK_sound (m upper : ℕ) :
    ∀ (k₀ k : ℕ) (cur rest : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))),
      checkMKGoK m upper k₀ cur = some rest →
      k₀ ≤ k → k ≤ upper → k ≠ 8 →
      ∃ qs, checkMK m k qs = true := by
  intro k₀
  by_cases h : k₀ > upper
  · intro k cur rest _ hk0 hku _
    omega
  · intro k cur rest hgo hk0 hku hk8
    unfold checkMKGoK at hgo
    simp only [h, ↓reduceIte] at hgo
    by_cases h8 : k₀ = 8
    · subst h8
      simp only [beq_self_eq_true, ↓reduceIte] at hgo
      exact checkMKGoK_sound m upper 9 k cur rest hgo (by omega) hku hk8
    · have hb8 : (k₀ == 8) = false := by simp [beq_eq_false_iff_ne, h8]
      simp only [hb8, Bool.false_eq_true, ↓reduceIte] at hgo
      cases cur with
      | nil => simp at hgo
      | cons head tail =>
        rcases head with ⟨m', k', qs⟩
        dsimp only at hgo
        by_cases hc : ((m' == m && k' == k₀) && checkMK m k₀ qs) = true
        · rw [if_pos hc] at hgo
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases eq_or_lt_of_le hk0 with rfl | hgt
          · exact ⟨qs, hc.2⟩
          · exact checkMKGoK_sound m upper (k₀ + 1) k tail rest hgo (by omega) hku hk8
        · rw [if_neg hc] at hgo; cases hgo
termination_by k₀ => upper + 1 - k₀

private lemma checkMKCover_sound :
    ∀ (tbl : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) (m₀ : ℕ) (ws : List (ℕ × ℕ × ℕ)),
      checkMKCover tbl m₀ ws = true →
      ∀ i (hi : i < ws.length) k, 3 ≤ k → k < (ws[i]'hi).1 → k ≤ m₀ + i → k ≠ 8 →
        ∃ qs, checkMK (m₀ + i) k qs = true := by
  intro tbl m₀ ws
  induction ws generalizing tbl m₀ with
  | nil => intro _ i hi; simp at hi
  | cons w ws ih =>
    intro h i hi k hk3 hkj hkm hk8
    simp only [checkMKCover] at h
    cases hgo : checkMKGoK m₀ (min (w.1 - 1) m₀) 3 tbl with
    | none => simp [hgo] at h
    | some tbl' =>
      simp only [hgo] at h
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero] at hkj hkm ⊢
        have hku : k ≤ min (w.1 - 1) m₀ := by omega
        exact checkMKGoK_sound m₀ (min (w.1 - 1) m₀) 3 k tbl tbl' hgo hk3 hku hk8
      | succ i =>
        have hi' : i < ws.length := by simpa using hi
        have heq : m₀ + (i + 1) = m₀ + 1 + i := by omega
        rw [heq] at hkm ⊢
        exact ih tbl' (m₀ + 1) h i hi' k hk3 (by simpa using hkj) hkm hk8

private def checkAll : Bool :=
  checkSteps && checkMKCover mkTbl 1 stepTbl

set_option maxHeartbeats 1600000 in
private lemma checkAll_ok : checkAll = true := by
  decide +kernel

private lemma ne_of_checkMK {m n k : ℕ} {qs : List (ℕ × ℕ × ℕ)}
    (hchk : checkMK m k qs = true) (hn : n ≤ m - k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  simp only [checkMK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq] at hchk
  obtain ⟨hqs, hcov⟩ := hchk
  obtain ⟨⟨j, p, e⟩, hmem, hdiv⟩ := hcov n (by omega)
  have hq := hqs (j, p, e) hmem
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨⟨⟨⟨hj1, hjk⟩, hpB⟩, he1⟩, hmod⟩ := hq
  dsimp only at hdiv
  exact ne_of_pp_witness (prime_of_isPrimeB hpB) he1 hj1 hjk (Nat.dvd_of_mod_eq_zero hmod) hdiv

end Erdos677H1Small

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R4_H1_R1.H1 := by
  intro m n k hm hk hk8 hmnk
  have hm1 : 1 ≤ m := by omega
  rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
  · rw [Erdos677H1Small.lcmInterval_one, Erdos677H1Small.lcmInterval_one]
    omega
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
  · rw [Erdos677H1Small.lcmInterval_two]
    have hlt : (n + 1) * (n + 2) < (m + 1) * (m + 2) := by nlinarith
    have hle : Finset.lcmInterval n 2 ≤ (n + 1) * (n + 2) := by
      rw [Erdos677H1Small.lcmInterval_two]
    omega
  have hall := (Bool.and_eq_true _ _).mp Erdos677H1Small.checkAll_ok
  have hsteps := (Bool.and_eq_true _ _).mp hall.1
  have hlen : Erdos677H1Small.stepTbl.length = 300 := eq_of_beq hsteps.1
  have hi : m - 1 < Erdos677H1Small.stepTbl.length := by omega
  have hstep := Erdos677H1Small.checkStepsAux_sound 1 Erdos677H1Small.stepTbl hsteps.2 (m - 1) hi
  have hm_eq : 1 + (m - 1) = m := by omega
  rw [hm_eq] at hstep
  set w := Erdos677H1Small.stepTbl[m - 1]'hi
  by_cases hkj : w.1 ≤ k
  · rcases w with ⟨j, p, e⟩
    simp only [Erdos677H1Small.checkStepEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
    obtain ⟨⟨⟨⟨hj1, hpB⟩, he1⟩, hgt⟩, hmod⟩ := hstep
    exact Erdos677H1Small.ne_of_step (Erdos677H1Small.prime_of_isPrimeB hpB) he1 hj1 hkj
      (by omega) hgt (Nat.dvd_of_mod_eq_zero hmod)
  · have hcov := Erdos677H1Small.checkMKCover_sound Erdos677H1Small.mkTbl 1 Erdos677H1Small.stepTbl
      hall.2 (m - 1) hi k (by omega) (by dsimp [w] at hkj; omega) (by omega) hk8
    rw [hm_eq] at hcov
    obtain ⟨qs, hqs⟩ := hcov
    exact Erdos677H1Small.ne_of_checkMK hqs (by omega)
