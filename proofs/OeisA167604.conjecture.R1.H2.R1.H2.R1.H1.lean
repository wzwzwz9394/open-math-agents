import OMAReductions.R_OeisA167604_conjecture_R1_H2_R1_H2_R1

/-
# All primes at most 300 occur in the first 63 terms of Chua's sequence

For a prefix product N and a factorization N = d e, any prime q dividing
d + e divides d² + N. If q divides N, it must divide both d and e, hence
q² divides N. Otherwise it suffices to rule out all residues of d modulo q.
This gives a short certificate for the *least* factor without ever forming
the product indexed by all divisors of N.

Sequence and initial terms: https://oeis.org/A167604
The residue obstruction is also described by Booker, arXiv:1605.08929.
-/

-- Step OeisA167604.conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @huynd2210

namespace ChuaPrefix
open OeisA167604

private def composite (q : ℕ) : Bool :=
  (List.range 18).any fun k => decide (1 < k ∧ k < q ∧ q % k = 0)

private lemma no_composite {q : ℕ} (hq : q.Prime) : composite q ≠ true := by
  intro h
  simp only [composite, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, hk, hkq, hdiv⟩ := h
  rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hdiv) with h | h <;> omega

private def exclude (N q : ℕ) : Bool :=
  decide (q < 2) || composite q ||
    (if N % q = 0 then decide (N % (q*q) ≠ 0)
     else (List.range q).all fun x => decide ((x*x + N) % q ≠ 0))

private lemma exclude_sound {N q d e : ℕ} (hq : q.Prime) (hc : exclude N q)
    (hN : d * e = N) (h : q ∣ d + e) : False := by
  have ht := hq.two_le
  unfold exclude at hc
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (hsmall | hcomp) | hc
  · omega
  · exact no_composite hq hcomp
  split at hc
  · rename_i hdiv
    apply of_decide_eq_true hc
    apply Nat.mod_eq_zero_of_dvd
    rw [← hN] at hdiv ⊢
    obtain hd | he := hq.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hdiv)
    · exact Nat.mul_dvd_mul hd (by simpa using Nat.dvd_sub h hd)
    · exact Nat.mul_dvd_mul (by simpa using Nat.dvd_sub h he) he
  · have hx := (List.all_eq_true.mp hc) (d % q) (List.mem_range.mpr (Nat.mod_lt d hq.pos))
    apply of_decide_eq_true hx
    have hv : q ∣ d*d + N := by
      rw [← hN, ← Nat.mul_add]
      exact dvd_mul_of_dvd_right h d
    calc
      _ = (d*d + N) % q := by rw [Nat.add_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.add_mod]
      _ = 0 := Nat.mod_eq_zero_of_dvd hv

private def accepts (N p d : ℕ) : Bool :=
  decide (N ≠ 0 ∧ 1 < p ∧ N % d = 0 ∧ (d + N / d) % p = 0) &&
  (List.range p).all (exclude N)

private lemma next_eq {N p d : ℕ} (h : accepts N p d) : OeisA167604.next N = p := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hN, hp, hd, hpd⟩, hcheck⟩ := h
  let M := ∏ k ∈ N.divisors, (k + N / k)
  have hdiv : p ∣ M := by
    have hm : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd, hN⟩
    exact dvd_trans (Nat.dvd_of_mod_eq_zero hpd)
      (Finset.dvd_prod_of_mem (fun k => k + N / k) hm)
  have hne : M ≠ 1 := fun H => by
    rw [H] at hdiv
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hdiv)
  have hq := Nat.minFac_prime hne
  change M.minFac = p
  apply le_antisymm (Nat.minFac_le_of_dvd hp hdiv)
  by_contra! hlt
  have pick (s : Finset ℕ) (hdv : M.minFac ∣ ∏ k ∈ s, (k + N / k)) :
      ∃ k ∈ s, M.minFac ∣ k + N / k := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty] at hdv; exact False.elim (hq.not_dvd_one hdv)
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk] at hdv
      rcases hq.dvd_mul.mp hdv with hfirst | hrest
      · exact ⟨k, Finset.mem_insert_self .., hfirst⟩
      obtain ⟨j, hj, hjq⟩ := ih hrest
      exact ⟨j, Finset.mem_insert_of_mem hj, hjq⟩
  obtain ⟨k, hk, hkq⟩ := pick N.divisors (Nat.minFac_dvd M)
  exact exclude_sound hq (hcheck _ (List.mem_range.mpr hlt))
    (Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1) hkq

private def run : ℕ → List (ℕ × ℕ) → Bool
  | N, [] => (List.range 301).all fun p =>
      decide (p < 2) || composite p || decide (N % p = 0)
  | N, (p, d) :: tail => accepts N p d && run (N * p) tail

private lemma run_sound (rows : List (ℕ × ℕ)) (i : ℕ) (h : run (product i) rows)
    {p : ℕ} (hp : p.Prime) (hle : p ≤ 300) : p ∣ product (i + rows.length) := by
  induction rows generalizing i with
  | nil =>
    simp only [run, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h p (List.mem_range.mpr (by omega)) with (hsmall | hcomp) | hd
    · exact False.elim ((not_lt_of_ge hp.two_le) hsmall)
    · exact False.elim (no_composite hp hcomp)
    · simpa using Nat.dvd_of_mod_eq_zero hd
  | cons row tail ih =>
    obtain ⟨q, d⟩ := row
    rw [run, Bool.and_eq_true] at h
    have hs : product (i + 1) = product i * q := by
      rw [product, next_eq h.1]
    rw [List.length_cons, show i + (tail.length + 1) = i + 1 + tail.length by omega]
    exact ih (i + 1) (by rw [hs]; exact h.2)

private def certificate : List (ℕ × ℕ) :=
  [(2, 1), (3, 1), (5, 2), (11, 5), (37, 15), (13, 6), (7, 3),
   (29, 5), (17, 1), (19, 3), (43, 39), (23, 10), (47, 10), (41, 91),
   (53, 10), (31, 5), (61, 34), (59, 41), (67, 29), (79, 21), (83, 65),
   (73, 57), (97, 17), (71, 53), (101, 6), (89, 26), (103, 53), (127, 155),
   (107, 79), (113, 61), (137, 35), (131, 13), (139, 62), (109, 73), (149, 38),
   (151, 87), (163, 57), (157, 101), (167, 118), (173, 97), (193, 23), (211, 193),
   (179, 115), (191, 21), (181, 34), (223, 1), (199, 83), (197, 89), (233, 26),
   (227, 39), (229, 157), (239, 149), (241, 11), (251, 59), (257, 23), (307, 113),
   (281, 43), (269, 34), (271, 19), (293, 130), (263, 231), (277, 241), (283, 34)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem verified : run 1 certificate = true := by decide +kernel

theorem covers {p : ℕ} (hp : p.Prime) (hle : p ≤ 300) : p ∣ product 63 :=
  run_sound certificate 0 verified hp hle

end ChuaPrefix

theorem OMA.solution : OMA.R_OeisA167604_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro p hp hle hmissing
  exact False.elim (hmissing 63 (ChuaPrefix.covers hp hle))
