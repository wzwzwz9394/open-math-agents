import OMAStatements.S_oeis_a372078
import Mathlib

/-!
# OEIS A372078

For a composite term x followed by y, the essential estimate is

    2 ∣ x ∧ ¬ 3 ∣ x  →  2y < 3x ∨ y ≤ 471.

In a first appearance of p as a factor of 3p, the previous term x must
be even and coprime to 3. Just one step earlier 2p was eligible, giving
x ≤ 2p and hence p ≤ 157. A separate check classifies these small primes.

The estimate is proved by strong induction on x. Three simultaneous
successor bounds give different sets of possible predecessors of a large
greedy choice. A two-coloring argument bounds exceptional runs, and a
sieve with an explicit mean-cost estimate controls the other choices.
In particular the top part of the odd test interval is charged together
with a second progression consisting of odd multiples of 3. The same
choices supply witnesses of coprimality for most of the lower interval.

The initial interval through x = 3200000 is verified by replaying the
greedy rule. The acceleration of the replay is justified inside Lean.
-/

/-!
The sequence and its correspondence with the official list model are adapted from
Air-crypto's A372078 reduction R1. The small prime check is adapted from its H1 proof.
https://github.com/lefttosolve2/open-math-agents/tree/e91a9ed0739496d37523b3c9be21a2cb743ee7d0
The recurrence, sieve, estimates, coloring argument and finite replay below also use
the A373789 proof by this project, with its earlier credits retained.
-/
namespace Greedy373

/-- `a 1 = 1`, `a 2 = 2`, `a 3 = 3`; for `n > 3`, the least positive integer not among
`a 1, ..., a (n - 1)` that is coprime to `a (n - 1)` and has a common factor with one of
`a 1, ..., a (n - 2)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 3 then n
  else sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧
      Nat.Coprime x (a (n - 1)) ∧
      ∃ i : Fin n, 0 < (i : ℕ) ∧ (i : ℕ) + 2 ≤ n ∧ 1 < Nat.gcd x (a i)}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

def Eligible (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
    x.Coprime (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < x.gcd (a i)

theorem seed {n : ℕ} (hn : n ≤ 3) : a n = n := by
  rw [a.eq_def, dif_pos hn]

theorem rule {n : ℕ} (hn : 3 < n) : a n = sInf {x | Eligible n x} := by
  conv_lhs => rw [a.eq_def]
  rw [dif_neg (not_le_of_gt hn)]
  congr 1
  ext x
  unfold Eligible
  constructor
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    exact ⟨hx, fun j hj hjn => hf ⟨j,hjn⟩ hj, hc, i,hi,hin,hg⟩
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    exact ⟨hx, fun j hj => hf j hj j.isLt, hc, ⟨i,by omega⟩,hi,hin,hg⟩

theorem selected {n : ℕ} (hn : 3 < n) : Eligible n (a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : ∀ i, 0 < i → i < n → 0 < a i := by
      intro i hi hin
      by_cases h : i ≤ 3
      · simpa [seed h] using hi
      · exact (ih i hin (by omega)).1
    have hn2 : 1 < a (n-2) := by
      by_cases h : n-2 ≤ 3
      · rw [seed h]
        omega
      · have hp := hpos (n-2) (by omega) (by omega)
        have hf := (ih (n-2) (by omega) (by omega)).2.1 1 (by decide) (by omega)
        rw [seed (by decide : 1 ≤ 3)] at hf
        omega
    have hc : (a (n-2)).Coprime (a (n-1)) := by
      by_cases h : n-1 ≤ 3
      · have he : n = 4 := by omega
        subst n
        simpa only [show 4-2=2 by decide, show 4-1=3 by decide,
          seed (by decide : 2 ≤ 3), seed (by decide : 3 ≤ 3)] using (by decide : Nat.Coprime 2 3)
      · have hh := (ih (n-1) (by omega) (by omega)).2.2.1
        simpa only [show n-1-1=n-2 by omega] using hh.symm
    let M := (∑ i : Fin n, a i) + 1
    let y := a (n-2) * (1 + M * a (n-1))
    have hypos : 0 < y := by
      dsimp [y]
      positivity
    have hg : Nat.Coprime (1+M*a (n-1)) (a (n-1)) := by
      rw [Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have hlarge : M ≤ y := by
      have hm := hpos (n-1) (by omega) (by omega)
      calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * a (n-1) := Nat.mul_le_mul_left _ hm
        _ ≤ 1 + M * a (n-1) := by omega
        _ ≤ y := by
          dsimp [y]
          simpa using Nat.mul_le_mul_right (1+M*a (n-1)) (show 1 ≤ a (n-2) by omega)
    have hy : Eligible n y := by
      refine ⟨hypos, ?_, hc.mul_left hg, n-2, by omega, by omega, ?_⟩
      · intro i _ hi he
        have hl : a i ≤ ∑ j : Fin n, a j :=
          Finset.single_le_sum (f := fun j : Fin n => a j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨i,hi⟩)
        dsimp [M] at hlarge
        omega
      · have hd : a (n-2) ∣ y.gcd (a (n-2)) :=
          Nat.dvd_gcd (dvd_mul_right _ _) dvd_rfl
        exact hn2.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hypos) hd)
    rw [rule hn]
    exact Nat.sInf_mem (s := {x | Eligible n x}) ⟨y,hy⟩

theorem minimal {n x : ℕ} (hn : 3 < n) (hx : Eligible n x) : a n ≤ x := by
  rw [rule hn]
  exact Nat.sInf_le hx

theorem pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases h : n ≤ 3
  · simpa [seed h] using hn
  · exact (selected (by omega)).1

theorem gcd_gt {p x y : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hpx : p ∣ x) (hpy : p ∣ y) : 1 < x.gcd y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hpx hpy))

theorem index_gt_three {p n : ℕ} (hp : 3 < p) (hn : 0 < n)
    (h : p ∣ a n) : 3 < n := by
  by_contra! H
  rw [seed H] at h
  have := Nat.le_of_dvd hn h
  omega

theorem factor_order {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : 0 < n) (hdq : q ∣ a n) : ∃ i, 0 < i ∧ i < n ∧ p ∣ a i := by
  by_cases hq3 : q ≤ 3
  · have hp2 := hp.two_le
    have he : p = 2 := by omega
    have he' : q = 3 := by omega
    subst p
    subst q
    refine ⟨2, by decide, ?_, by rw [seed (by decide : 2 ≤ 3)]⟩
    by_contra! H
    rw [seed (by omega : n ≤ 3)] at hdq
    have := Nat.le_of_dvd hn hdq
    omega
  by_contra! H
  have hExists : ∃ j, 0 < j ∧ q ∣ a j := ⟨n,hn,hdq⟩
  let j := Nat.find hExists
  obtain ⟨hj,hqj⟩ := Nat.find_spec hExists
  have hjn : j ≤ n := Nat.find_min' hExists ⟨hn,hdq⟩
  have hj3 := index_gt_three (by omega : 3 < q) hj hqj
  have hp_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬p ∣ a i :=
    H i hi (by omega)
  have hq_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬q ∣ a i := by
    intro h
    exact (Nat.find_min hExists hij) ⟨hi,h⟩
  obtain ⟨m,hm⟩ := hqj
  have hm0 : 0 < m := by
    by_contra! hh
    have he : m = 0 := by omega
    have hjpos := pos hj
    rw [hm, he, mul_zero] at hjpos
    omega
  obtain ⟨_,_,hc,i,hi,hij,hg⟩ := selected hj3
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hri := hd.trans (Nat.gcd_dvd_right _ _)
  have hrj := hd.trans (Nat.gcd_dvd_left _ _)
  have hrq : r ≠ q := by
    rintro rfl
    exact hq_before i hi (by omega) hri
  rw [hm] at hrj
  have hrm : r ∣ m := (hr.dvd_mul.mp hrj).resolve_left
    (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
  have hpm : 0 < p*m := Nat.mul_pos hp.pos hm0
  have Hx : Eligible j (p*m) := by
    refine ⟨hpm, ?_, ?_, i, hi,hij,gcd_gt hr hpm (hrm.trans (dvd_mul_left m p)) hri⟩
    · intro u hu huj he
      have h : p ∣ a u := he ▸ dvd_mul_right p m
      exact hp_before u hu huj h
    · have hm' : m.Coprime (a (j-1)) := hc.of_dvd_left (by rw [hm]; exact dvd_mul_left m q)
      exact (hp.coprime_iff_not_dvd.mpr (hp_before (j-1) (by omega) (by omega))).mul_left hm'
  have hless := Nat.mul_lt_mul_of_pos_right hpq hm0
  rw [← hm] at hless
  exact (not_lt_of_ge (minimal hj3 Hx)) hless

open OMA.S_oeis_a372078 (L)

noncomputable def history (n : ℕ) : List ℕ :=
  ((List.range' 1 n).map a).reverse

theorem prefix_succ (n : ℕ) : history (n+1) = a (n+1) :: history n := by
  simp [history, List.range'_1_concat, Nat.add_comm]

theorem mem_prefix {n x : ℕ} : x ∈ history n ↔ ∃ i, 0 < i ∧ i ≤ n ∧ a i = x := by
  simp only [history, List.mem_reverse, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i,⟨hi,hin⟩,he⟩
    exact ⟨i,by omega,by omega,he⟩
  · rintro ⟨i,hi,hin,he⟩
    exact ⟨i,⟨by omega,by omega⟩,he⟩

theorem next_prefix (k : ℕ) :
    OMA.S_oeis_a372078.next (history (k+3)) = a (k+4) := by
  rw [show history (k+3) = a (k+3) :: history (k+2) from prefix_succ (k+2)]
  rw [OMA.S_oeis_a372078.next, rule (by omega : 3 < k+4)]
  refine congrArg sInf ?_
  ext x
  have hmem : x ∈ a (k+3) :: history (k+2) ↔ ∃ i, 0 < i ∧ i ≤ k+3 ∧ a i = x := by
    rw [← prefix_succ (k+2), mem_prefix]
  simp only [Set.mem_ofPred_eq, Eligible, show k+4-1=k+3 by omega, hmem]
  constructor
  · rintro ⟨hx,hfresh,hc,y,hy,hng⟩
    obtain ⟨i,hi,hil,rfl⟩ := mem_prefix.mp hy
    refine ⟨hx, ?_, hc, i,hi,by omega, ?_⟩
    · intro j hj hj' he
      exact hfresh ⟨j,hj,by omega,he⟩
    · have hpos := Nat.gcd_pos_of_pos_left (a i) hx
      change x.gcd (a i) ≠ 1 at hng
      omega
  · rintro ⟨hx,hfresh,hc,i,hi,hil,hgt⟩
    refine ⟨hx, ?_, hc, a i, mem_prefix.mpr ⟨i,hi,by omega,rfl⟩, ne_of_gt hgt⟩
    rintro ⟨j,hj,hj',he⟩
    exact hfresh j hj (by omega) he

theorem prefixes_match (k : ℕ) : L k = history (k+3) := by
  induction k with
  | zero =>
    change [3,2,1] = [a 3,a 2,a 1]
    rw [seed (by decide : 3≤3), seed (by decide : 2≤3), seed (by decide : 1≤3)]
  | succ k ih =>
    calc
      L (k+1) = OMA.S_oeis_a372078.next (L k) :: L k := rfl
      _ = a (k+4) :: history (k+3) := by rw [ih, next_prefix k]
      _ = history (k+3+1) := (prefix_succ (k+3)).symm
      _ = history (k+1+3) := by rfl

theorem list_model_eq {n : ℕ} (hn : 0 < n) : OMA.S_oeis_a372078.a n = a n := by
  simp only [OMA.S_oeis_a372078.a, prefixes_match, history, List.reverse_reverse]
  have h : n-1 < ((List.range' 1 (n+3)).map a).length := by simp; omega
  rw [List.getD_eq_getElem _ 0 h, List.getElem_map, List.getElem_range'_1]
  congr 1
  omega

/- Below we reuse the basic greedy-sequence lemmas of Takagi-Keen, R1 for A373789.
https://github.com/lefttosolve2/open-math-agents/pull/278849 -/

/-!
The prime-order argument, from selected through prime_order, is adapted
from Air-crypto's proof for A373390. The list recurrence is handled here.
Source: https://github.com/lefttosolve2/open-math-agents/pull/175401
-/
theorem injective : Function.Injective a := by
  have hne (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    by_cases hi : i = 0
    · subst i
      rw [seed (by decide : 0 ≤ 3)]
      exact (pos hij).ne
    by_cases hj : j ≤ 3
    · rw [seed (by omega : i ≤ 3), seed hj]
      omega
    · exact (selected (by omega : 3 < j)).2.1 i (by omega) hij
  intro i j h
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (hne i j hh h).elim
  · exact hh
  · exact (hne j i hh h.symm).elim

theorem adjacent {n : ℕ} (hn : 0 < n) : (a (n+1)).Coprime (a n) := by
  by_cases h : 3 < n+1
  · simpa using (selected h).2.2.1
  · have hn2 : n ≤ 2 := by omega
    interval_cases n <;> simp only [seed (by decide : 1 ≤ 3), seed (by decide : 2 ≤ 3),
      seed (by decide : 3 ≤ 3)] <;> decide

theorem not_prev_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ a (n+1)) : ¬ p ∣ a n := by
  intro h
  have h' := Nat.dvd_gcd hd h
  rw [show (a (n+1)).gcd (a n) = 1 from adjacent hn] at h'
  exact hp.not_dvd_one h'

theorem prime_eligible {p i n : ℕ} (hp : p.Prime)
    (hi : 0 < i) (hin : i+2 ≤ n) (hd : p ∣ a i)
    (hn : ¬p ∣ a (n-1)) (hf : ∀ j, 0 < j → j < n → a j ≠ p) :
    (0 < p ∧ (∀ i, 0 < i → i < n → a i ≠ p) ∧
      Nat.Coprime p (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd p (a i)) :=
  ⟨hp.pos, hf, hp.coprime_iff_not_dvd.mpr hn, i, hi, hin, gcd_gt hp hp.pos dvd_rfl hd⟩

open Classical in
/-- A372072(m): the index where `m` appears in A373390, or `-1` if it never appears. -/
noncomputable def w (m : ℕ) : ℤ :=
  if h : ∃ i, 1 ≤ i ∧ a i = m then ((Nat.find h : ℕ) : ℤ) else -1

theorem index_val {k x : ℕ} (hk : 0 < k) (he : a k = x) : w x = (k : ℤ) := by
  have hex : ∃ i, 1 ≤ i ∧ a i = x := ⟨k,hk,he⟩
  rw [w, dif_pos hex, injective ((Nat.find_spec hex).2.trans he.symm)]

-- Greedy comparison at any step after a common factor has appeared.
theorem capture {n m : ℕ} (hn : 3 < n) (hm : 0 < m) (hle : m ≤ a n)
    (hc : m.Coprime (a (n-1))) (hseen : ∃ t, 0 < t ∧ t < n ∧ 1 < m.gcd (a t)) :
    ∃ k, 0 < k ∧ k ≤ n ∧ a k = m := by
  by_cases hx : ∃ k, 0 < k ∧ k < n ∧ a k = m
  · obtain ⟨k,hk,hkn,e⟩ := hx
    exact ⟨k,hk,hkn.le,e⟩
  obtain ⟨t,ht,htn,hg⟩ := hseen
  have hne : t ≠ n-1 := by
    intro h
    rw [h, show m.gcd (a (n-1)) = 1 from hc] at hg
    omega
  have hu := minimal (x := m) hn
    ⟨hm, fun k hk hkn e => hx ⟨k,hk,hkn,e⟩, hc, t, ht, by omega, hg⟩
  exact ⟨n, by omega, le_rfl, le_antisymm hu hle⟩

def Cmp (x : ℕ) : Prop := 1 < x ∧ ¬ x.Prime

def Covered (m : ℕ) : Prop := ∃ p, Nat.Prime p ∧ p < m ∧ w m < w p

def Good (x y : ℕ) : Prop :=
  y < 4*x ∧ (¬ 2 ∣ x → 100*y < 103*x) ∧
  (2 ∣ x → ¬ 3 ∣ x → 2*y < 3*x ∨ y ≤ 471) ∧ (100*y < 183*x ∨ y ≤ 471)

def FiniteClaim : Prop :=
  (∀ n, 0 < n → a n ≤ 3200000 → Cmp (a n) → Good (a n) (a (n + 1))) ∧
  ∀ m, 10 < m → m ≤ 3200000 → ¬ Nat.Prime m → Covered m

def AllGood : Prop := ∀ n, 0 < n → Cmp (a n) → Good (a n) (a (n+1))

end Greedy373

namespace Greedy373
open Finset

theorem bigger {n : ℕ} (hn : 1 < n) : 1 < a n := by
  have h := pos (show 0 < n by omega)
  have he : a n ≠ 1 := fun e ↦ (show n ≠ 1 by omega)
    (injective (e.trans (seed (by decide : 1 ≤ 3)).symm))
  omega

theorem high_index {n x : ℕ} (hx : 500000 ≤ x) (hn : 0 < n) (h : x < a n) : 3 < n := by
  by_contra! e
  rw [seed e] at h
  omega

theorem three_primes {x v : ℕ} (hx : 500000 ≤ x) (hv : 0 < v) (hvx : v ≤ x) :
    ∃ p, Nat.Prime p ∧ p ≤ Nat.sqrt (x/4) ∧ ¬ p ∣ v := by
  let q := Nat.sqrt (x/4)
  have hq : 350 ≤ q := Nat.le_sqrt.mpr (by omega)
  have hx' : x < 4*(q+1)^2 := by
    have ht : x/4 < (q+1)^2 := Nat.lt_succ_sqrt' (x/4)
    omega
  have hc : 64*x < q^3 := by
    have h1 : x ≤ 5*q^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (q^2) hq, show 0 < q^2 by positivity]
  obtain ⟨p,hp,pl,pu⟩ := Nat.exists_prime_lt_and_le_two_mul (q/2) (by omega)
  obtain ⟨r,hr,rl,ru⟩ := Nat.exists_prime_lt_and_le_two_mul (q/4) (by omega)
  obtain ⟨s,hs,sl,su⟩ := Nat.exists_prime_lt_and_le_two_mul (q/8) (by omega)
  by_contra! he
  have hd : p*r*s ∣ v := by
    have hpr := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ r from fun h ↦
      (show p ≠ r by omega) ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))
    have hps := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ s from fun h ↦
      (show p ≠ s by omega) ((Nat.prime_dvd_prime_iff_eq hp hs).mp h))
    have hrs := hr.coprime_iff_not_dvd.mpr (show ¬ r ∣ s from fun h ↦
      (show r ≠ s by omega) ((Nat.prime_dvd_prime_iff_eq hr hs).mp h))
    exact (hps.mul_left hrs).mul_dvd_of_dvd_of_dvd
      (hpr.mul_dvd_of_dvd_of_dvd (he p hp (by omega)) (he r hr (by omega)))
      (he s hs (by omega))
  have hp' : q ≤ 2*p := by omega
  have hr' : q ≤ 4*r := by omega
  have hs' : q ≤ 8*s := by omega
  nlinarith only [hc,(Nat.le_of_dvd hv hd).trans hvx,
    Nat.mul_le_mul (Nat.mul_le_mul hp' hr') hs']

theorem active_small {x n r : ℕ} (hx : 500000 ≤ x) (hn : 0 < n) (h : x < a n)
    (hr : Nat.Prime r) (hrx : r^2 ≤ 4*x) :
    ∃ t, 0 < t ∧ t < n ∧ r ∣ a t := by
  have hex : ∃ i, 0 < i ∧ x < a i := ⟨n,hn,h⟩
  let j := Nat.find hex
  have hj := (Nat.find_spec hex).1
  have hh : x < a j := (Nat.find_spec hex).2
  have hj3 : 3 < j := high_index hx hj hh
  have hjn : j ≤ n := Nat.find_min' hex ⟨hn,h⟩
  have hvx : a (j-1) ≤ x := le_of_not_gt fun e ↦
    Nat.find_min hex (show j-1 < j by omega) ⟨by omega,e⟩
  obtain ⟨p,hp,hle,hno⟩ := three_primes hx (pos (by omega : 0 < j-1)) hvx
  have hq : 1 < a (j-2) := bigger (by omega)
  let q := (a (j-2)).minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ a (j-2) := Nat.minFac_dvd _
  have hqn : ¬ q ∣ a (j-1) := by
    rw [show j-1 = j-2+1 by omega]
    exact fun hd ↦ not_prev_dvd hqp (by omega : 0 < j-2) hd hqd
  have ha : ∃ u i, Nat.Prime u ∧ u ≤ Nat.sqrt (x/4) ∧ ¬u ∣ a (j-1) ∧
      0 < i ∧ i < j ∧ u ∣ a i := by
    rcases lt_or_ge p q with he|he
    · obtain ⟨i,hi,hij,hd⟩ := factor_order hp hqp he (by omega : 0 < j-2) hqd
      exact ⟨p,i,hp,hle,hno,hi,by omega,hd⟩
    · exact ⟨q,j-2,hqp,he.trans hle,hqn,by omega,by omega,hqd⟩
  obtain ⟨u,i,hu,hux,hun,hi,hij,hud⟩ := ha
  by_contra! hne
  have hrn : ¬ r ∣ a (j-1) := hne (j-1) (by omega) (by omega)
  have hprod : u*r ≤ x := by
    have hsq := Nat.le_sqrt'.mp hux
    have hsq' : u^2*4 ≤ x := by omega
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by omega)
    nlinarith only [Nat.mul_le_mul_left (u^2) hrx,Nat.mul_le_mul_right x hsq']
  have hc := (hu.coprime_iff_not_dvd.mpr hun).mul_left (hr.coprime_iff_not_dvd.mpr hrn)
  have hpos := Nat.mul_pos hu.pos hr.pos
  obtain ⟨k,hk,hkj,he⟩ := capture hj3 hpos (by omega) hc
    ⟨i,hi,hij,gcd_gt hu hpos (dvd_mul_right _ _) hud⟩
  have hlt : k < n := by
    by_contra! e
    rw [show k = j by omega] at he
    omega
  exact hne k hk hlt (he.symm ▸ (dvd_mul_left r u))

theorem ready {x n m : ℕ} (hx : 500000 ≤ x) (hn : 0 < n) (h : x < a n)
    (hm : Cmp m) (hmx : m ≤ 4*x) : ∃ t, 0 < t ∧ t < n ∧ 1 < m.gcd (a t) := by
  have hp := Nat.minFac_prime hm.1.ne'
  have h0 : 0 < m := Nat.zero_lt_of_lt hm.1
  obtain ⟨t,ht,htn,hd⟩ := active_small hx hn h hp ((Nat.minFac_sq_le_self h0 hm.2).trans hmx)
  exact ⟨t,ht,htn,gcd_gt hp h0 (Nat.minFac_dvd m) hd⟩

theorem passed {x n m : ℕ} (hx : 500000 ≤ x) (hn : 0 < n) (h : x < a n)
    (hm : Cmp m) (hmx : m ≤ 4*x) (hsmall : m < a n)
    (hc : m.Coprime (a (n-1))) : ∃ i, 0 < i ∧ i < n ∧ a i = m := by
  obtain ⟨i,hi,hin,he⟩ := capture (high_index hx hn h) (Nat.zero_lt_of_lt hm.1) hsmall.le hc
    (ready hx hn h hm hmx)
  exact ⟨i,hi,lt_of_le_of_ne hin (fun e ↦ hsmall.ne (he.symm.trans (congrArg a e))),he⟩

theorem must_meet {x n j : ℕ} (hx : 500000 ≤ x) (hn : 0 < n) (h : x < a n)
    (hm : Cmp (a j)) (hmx : a j ≤ x) (hnj : n ≤ j) :
    ¬ (a (n-1)).Coprime (a j) := by
  intro hc
  obtain ⟨i,_,hi,he⟩ := passed hx hn h hm (by omega) (by omega) hc.symm
  have := injective he
  omega

end Greedy373

/-! ## Explicit prime counts, sieve estimates, and coloring -/

/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Akula, PNT+ contributors
Adapted for A373789 from teorth/IEANTN 553c2f52fcbd0a25ebbb24d4c741dc593075c0e0, Solutions/RosserSchoenfeld1962.v1/RS12
(Chebyshev, Period, Factorial, FactorialBound). The weights and resulting bounds
below are specific to this problem.
-/
/-!
Factorial support extracted from PNT+'s `IEANTN/Chebyshev.lean` at
81eca5aa3fa4779883a9aeba18e49087c5366e0f. Only the declarations used by RS12 are retained;
blueprint metadata and the broad PNT+ imports are removed. The interval identity below
is extracted from `ZetaBounds.lean` at the same pin. See `../progress.yaml`.
-/

lemma Finset.Ioc_eq_Icc (M N : ℕ) : Finset.Ioc N M = Finset.Icc (N + 1) M := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

namespace Chebyshev
open Real Finsupp Finset
open ArithmeticFunction hiding log

noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, log n

theorem T.le (x : ℝ) (hx : 1 ≤ x) : T x ≤ x * log x - x + 1 + log x := by
  rw [T, ← Ico_insert_right <| Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne',
    sum_insert right_notMem_Ico]
  have : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) :=
    fun a ha _ _ hab ↦ log_le_log (lt_of_lt_of_le one_pos (by grind)) hab
  have : ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 :=
    calc ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n
        ≤ ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t := this.sum_le_integral_Ico <|
          Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by simp_all
  have h3 : ∀ t ∈ interior (Set.Ici 1), DifferentiableWithinAt ℝ (_root_.id * log - _root_.id) (interior (Set.Ici 1)) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := positivity)
  have h4 : ∀ t ∈ interior (Set.Ici 1), 0 ≤ deriv (fun t ↦ t * log t - t) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    have : DifferentiableAt ℝ (fun t ↦ t * log t) t := by fun_prop (disch := positivity)
    have hderiv : deriv (fun t ↦ t * log t - t) t = log t := by
      simp [show (fun t ↦ t * log t - t) = (fun t ↦ t * log t) - _root_.id by rfl,
        deriv_sub this differentiableAt_id, deriv_mul_log (by linarith)]
    exact hderiv ▸ log_nonneg (le_of_lt ht)
  have h5 : ContinuousOn (fun t ↦ t * log t - t) (Set.Ici 1) := by fun_prop
  have h2 : MonotoneOn (fun t ↦ t * log t - t) (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) h5 h3 h4
  have : (⌊x⌋₊ : ℝ) * log ⌊x⌋₊ - ⌊x⌋₊ ≤ x * log x - x := by
    exact h2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr hx) <| Nat.floor_le (by grind)
  linarith [log_le_log (by positivity) <| Nat.floor_le (by linarith)]

theorem T.ge (x : ℝ) (hx : 1 ≤ x) : T x ≥ x * log x - x + 1 - log x := by
  have hone_le_floor : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  simp only [T, ← Ico_insert_right hone_le_floor, sum_insert right_notMem_Ico]
  have mono_log : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) := fun a ha _ _ hab ↦
    log_le_log (lt_of_lt_of_le one_pos (by simpa using ha.1)) hab
  have h1 : ∀ n ≥ 1, ∑ i ∈ Ico 1 n, log (i + 1 : ℕ) = log n + ∑ i ∈ Ico 1 n, log i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => grind [Nat.Ico_succ_right_eq_insert_Ico]
  have sum_shift : ∑ i ∈ Ico 1 ⌊x⌋₊, log (i + 1 : ℕ) = log ⌊x⌋₊ + ∑ i ∈ Ico 1 ⌊x⌋₊, log i := by
    exact h1 ⌊x⌋₊ hone_le_floor
  have int_le_T : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t ≤ log ⌊x⌋₊ + ∑ n ∈ Ico 1 ⌊x⌋₊, log n := by
    linarith [mono_log.integral_le_sum_Ico hone_le_floor]
  have int_eq : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h2 : ∫ t in (⌊x⌋₊ : ℝ)..x, log t ≤ (x - ⌊x⌋₊) * log x := by
    calc ∫ t in (⌊x⌋₊ : ℝ)..x, log t
      ≤ ∫ _ in (⌊x⌋₊ : ℝ)..x, log x := (intervalIntegral.integral_mono_on (Nat.floor_le <| by linarith) intervalIntegral.intervalIntegrable_log'
            intervalIntegrable_const fun t ht ↦ log_le_log (lt_of_lt_of_le (by positivity) ht.1) ht.2)
      _ = (x - ⌊x⌋₊) * log x := by simp
  have target_le_int : x * log x - x + 1 - log x ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by
    calc x * log x - x + 1 - log x
        ≤ (x * log x - x + 1) - (x - ⌊x⌋₊) * log x := by nlinarith [log_nonneg hx, Nat.lt_floor_add_one x]
      _ ≤ (x * log x - x + 1) - ∫ t in (⌊x⌋₊ : ℝ)..x, log t := by grind
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by grind [integral_log]
  linarith

theorem T.eq_sum_Lambda (x : ℝ) : T x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * ⌊x / n⌋₊ := by
  unfold T
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta]
  rw [← Ioc_eq_Icc, sum_Ioc_mul_zeta_eq_sum]
  simp [Nat.floor_div_natCast]

noncomputable def E (ν : ℕ →₀ ℝ) (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * ⌊ x / m ⌋₊)

theorem T.weighted_eq_sum (ν : ℕ →₀ ℝ) (x : ℝ) : ν.sum (fun m w ↦ w * T (x/m)) = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * E ν (x/n) := by
  simp_rw [T.eq_sum_Lambda, E, Finsupp.mul_sum]
  rw [← sum_finsetSum_comm]
  apply Finsupp.sum_congr fun y hy ↦ ?_
  rw [Finset.mul_sum]
  by_cases hy : y = 0
  · simp [hy]
  have one_le_y : 1 ≤ (y : ℝ) := by grind [Nat.one_le_cast]
  by_cases hx : x < 1
  · simp [hx, show x / y < 1 from div_lt_one (by linarith)|>.mpr (by linarith)]
  apply sum_subset_zero_on_sdiff
  · apply Icc_subset_Icc_right
    gcongr
    exact div_le_self (by linarith) one_le_y
  · intro t ht
    simp only [mem_sdiff, mem_Icc, not_and, not_le] at ht
    simp only [mul_eq_zero, Nat.cast_eq_zero, Nat.floor_eq_zero]
    right
    right
    apply div_lt_one (by linarith)|>.mpr
    have := ht.2 ht.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith)|>.mp this
    rwa [mul_comm] at this
  · grind

noncomputable def e (x : ℝ) : ℝ :=
  (T x - (x * log x - x + 1))

lemma U_bound.lemma_2 (x : ℝ) (hx : 1 ≤ x) : |e x| ≤ log x := by
  rw [abs_le]
  unfold e
  constructor <;> linarith [T.ge x hx, T.le x hx]

end Chebyshev

section
open Real Finsupp Finset Chebyshev
open ArithmeticFunction hiding log
namespace Prime373

/-- A positive weighted-floor certificate controls a short multiplicative interval of psi. -/
theorem psi_diff_le_weighted {w : ℕ →₀ ℝ} {a x : ℝ} (ha : 1 ≤ a) (hx : 0 < x)
    (hpos : ∀ y ≥ 0, 0 ≤ Chebyshev.E w y)
    (hfirst : ∀ y ∈ Set.Ico 1 a, 1 ≤ Chebyshev.E w y) :
    ψ x - ψ (x / a) ≤ w.sum (fun m b ↦ b * Chebyshev.T (x / m)) := by
  unfold Chebyshev.psi
  rw [Chebyshev.T.weighted_eq_sum, ← Ioc_eq_Icc]
  have hsub : Ioc 0 ⌊x / a⌋₊ ⊆ Ioc 0 ⌊x⌋₊ := by
    apply Ioc_subset_Ioc_right
    gcongr
    exact div_le_self hx.le ha
  rw [← sum_sdiff_eq_sub hsub, ← sum_sdiff hsub]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_)
    (sum_nonneg fun n hn ↦ mul_nonneg vonMangoldt_nonneg (hpos _ (div_nonneg hx.le (by positivity))))
  have hn' := hn
  simp only [Finset.mem_sdiff, Finset.mem_Ioc, not_and, not_le] at hn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn'.1.1
  have hnle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn'.1.2
  have hsmall : x / a < n := (Nat.floor_lt (div_nonneg hx.le (by linarith))).mp (hn'.2 hn'.1.1)
  have he := hfirst (x / n) ⟨(one_le_div hnpos).mpr hnle,
    (div_lt_iff₀ hnpos).mpr (by nlinarith [(div_lt_iff₀ (by linarith : 0 < a)).mp hsmall])⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (vonMangoldt_nonneg (n := n))

end Prime373
end

section
namespace Prime373
def floorNumerator (cs : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (cs.map (fun dw => dw.2 * ((n / dw.1 : ℕ) : ℤ))).sum

end Prime373

end

section
open Real Finsupp Finset Chebyshev
namespace Prime373

/-- Interpret the integer certificate as finitely supported real weights. -/
noncomputable def realWeights (cs : List (ℕ × ℤ)) : ℕ →₀ ℝ :=
  (cs.map (fun dw => Finsupp.single dw.1 ((dw.2 : ℝ) / 6))).sum

theorem realWeights_sum (cs : List (ℕ × ℤ)) (f : ℕ → ℝ) :
    (realWeights cs).sum (fun m b => b * f m) =
      (cs.map (fun dw => ((dw.2 : ℝ) / 6) * f dw.1)).sum := by
  induction cs with
  | nil => simp [realWeights]
  | cons dw cs ih =>
    simp only [realWeights, List.map_cons, List.sum_cons] at *
    rw [Finsupp.sum_add_index (by simp) (by intros; ring), Finsupp.sum_single_index (by simp), ih]

theorem E_realWeights (cs : List (ℕ × ℤ)) (y : ℝ) :
    Chebyshev.E (realWeights cs) y = (floorNumerator cs ⌊y⌋₊ : ℝ) / 6 := by
  rw [Chebyshev.E, realWeights_sum]
  induction cs with
  | nil => simp [floorNumerator]
  | cons dw cs ih =>
    simp only [List.map_cons, List.sum_cons, floorNumerator, Int.cast_add, Int.cast_mul,
      Int.cast_natCast] at *
    rw [← Nat.floor_div_natCast, ih]
    ring

/-- A divisible period translates every individual floor by an integer. -/
private theorem floorNumerator_add_period (cs : List (ℕ × ℤ)) {P : ℕ}
    (hd : ∀ dw ∈ cs, dw.1 ∣ P) (n : ℕ) :
    floorNumerator cs (n + P) = floorNumerator cs n + floorNumerator cs P := by
  induction cs with
  | nil => simp [floorNumerator]
  | cons dw cs ih =>
    have hdiv := hd dw (by simp)
    have hrest : ∀ dw ∈ cs, dw.1 ∣ P := fun dw h => hd dw (by simp [h])
    simp only [floorNumerator, List.map_cons, List.sum_cons] at *
    rw [Nat.add_div_of_dvd_left hdiv, Nat.cast_add, mul_add, ih hrest]
    ring

/-- Balance makes the floor kernel depend only on one finite period. -/
theorem floorNumerator_mod_period (cs : List (ℕ × ℤ)) {P : ℕ} (_hP : 0 < P)
    (hd : ∀ dw ∈ cs, dw.1 ∣ P) (hb : floorNumerator cs P = 0) (n : ℕ) :
    floorNumerator cs n = floorNumerator cs (n % P) := by
  have hp (m q : ℕ) : floorNumerator cs (m + q * P) = floorNumerator cs m := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, floorNumerator_add_period cs hd, hb, add_zero, ih]
  have hn : n % P + (n / P) * P = n := by simpa only [Nat.mul_comm] using Nat.mod_add_div n P
  calc
    floorNumerator cs n = floorNumerator cs (n % P + (n / P) * P) := congrArg _ hn.symm
    _ = floorNumerator cs (n % P) := hp _ _

end Prime373
end

section
open Real Finsupp Finset Chebyshev
namespace Prime373

noncomputable def slope (cs : List (ℕ × ℤ)) : ℝ :=
  - (cs.map (fun dw => (dw.2 : ℝ) / 6 * log dw.1 / dw.1)).sum

def weightSum (cs : List (ℕ × ℤ)) : ℤ := (cs.map Prod.snd).sum

def weightAbsSum (cs : List (ℕ × ℤ)) : ℤ := (cs.map (fun dw => |dw.2|)).sum

/-- A single weighted factorial term, with its error measured at x. -/
private theorem weighted_T_term {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 0 < m)
    (hmx : (m : ℝ) ≤ x) (b : ℝ) :
    b * Chebyshev.T (x / m) ≤
      (b / m) * (x * log x - x) - (b * log m / m) * x + b + |b| * log x := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : 1 ≤ x / m := (one_le_div hmp).mpr hmx
  have hb := Chebyshev.U_bound.lemma_2 (x / m) hy
  have hlog : log (x / m) ≤ log x := Real.log_le_log (by positivity)
    (div_le_self (by linarith) (by exact_mod_cast hm))
  have herr : b * Chebyshev.e (x / m) ≤ |b| * log x := by
    calc
      _ ≤ |b * Chebyshev.e (x / m)| := le_abs_self _
      _ = |b| * |Chebyshev.e (x / m)| := abs_mul _ _
      _ ≤ |b| * log x := mul_le_mul_of_nonneg_left (hb.trans hlog) (abs_nonneg _)
  rw [Chebyshev.e] at herr
  rw [Real.log_div (by linarith : x ≠ 0) hmp.ne'] at herr
  linear_combination herr

/-- Cancellation removes the x log x term; the remaining constants are finite sums. -/
theorem weighted_T_upper (cs : List (ℕ × ℤ)) {x : ℝ} (hx : 1 ≤ x)
    (hs : ∀ dw ∈ cs, 0 < dw.1 ∧ (dw.1 : ℝ) ≤ x)
    (hc : (cs.map (fun dw => (dw.2 : ℝ) / 6 / dw.1)).sum = 0) :
    (realWeights cs).sum (fun m b => b * Chebyshev.T (x / m)) ≤
      slope cs * x + (weightSum cs : ℝ) / 6 +
        ((weightAbsSum cs : ℝ) / 6) * log x := by
  rw [realWeights_sum]
  have hb := List.sum_le_sum (l := cs) (fun dw hd => weighted_T_term hx (hs dw hd).1
    (hs dw hd).2 ((dw.2 : ℝ) / 6))
  have heq : (cs.map (fun dw =>
      ((dw.2 : ℝ) / 6 / dw.1) * (x * log x - x) -
      ((dw.2 : ℝ) / 6 * log dw.1 / dw.1) * x +
      (dw.2 : ℝ) / 6 + |(dw.2 : ℝ) / 6| * log x)).sum =
      (cs.map (fun dw => (dw.2 : ℝ) / 6 / dw.1)).sum * (x * log x - x) +
      slope cs * x + (weightSum cs : ℝ) / 6 +
        ((weightAbsSum cs : ℝ) / 6) * log x := by
    clear hc hs hb
    induction cs with
    | nil => simp [slope, weightSum, weightAbsSum]
    | cons dw cs ih =>
      simp only [List.map_cons, List.sum_cons, slope, weightSum, weightAbsSum,
        Int.cast_add, Int.cast_abs] at *
      rw [ih]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      ring
  rw [heq, hc, zero_mul, zero_add] at hb
  exact hb

end Prime373

end

section
open Real Finsupp Finset Chebyshev
open ArithmeticFunction hiding log

namespace Prime373

theorem neg_weight_below {w : ℕ →₀ ℝ} {x : ℝ} (_hx : 0 < x)
    (hm : ∀ t, -1 ≤ Chebyshev.E w t) :
    -psi x ≤ w.sum (fun m b ↦ b * Chebyshev.T (x / m)) := by
  unfold Chebyshev.psi
  rw [Chebyshev.T.weighted_eq_sum, ← Ioc_eq_Icc, ← sum_neg_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  simpa only [mul_neg, mul_one] using
    mul_le_mul_of_nonneg_left (hm (x/n)) (vonMangoldt_nonneg (n := n))

theorem frac_log_bound (x : ℝ) (hx : 400000 ≤ x) : log x ≤ 14 * x / 400000 := by
  have hp : 0 < x := by linarith
  have hbase : log (400000 : ℝ) ≤ 14 := by
    have h : log (400000:ℝ) ≤ log (2^19) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 400000 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  linarith

end Prime373
end

namespace Prime373
open Real Finsupp Finset Chebyshev

theorem powlog {a b p q : ℕ} (hp : 0 < p) (_hq : 0 < q)
    (h : p^a ≤ q^b) : a * log p ≤ b * log q := by
  have hh : (p:ℝ)^a ≤ (q:ℝ)^b := by exact_mod_cast h
  have := log_le_log (by positivity) hh
  rwa [log_pow, log_pow] at this

theorem log5 : 1.6094 ≤ log 5 ∧ log 5 ≤ 1.6095 := by
  have h := powlog (a:=339) (b:=146) (p:=2) (q:=5) (by decide) (by decide) (by decide +kernel)
  have g := powlog (a:=205) (b:=476) (p:=5) (q:=2) (by decide) (by decide) (by decide +kernel)
  norm_num at h g
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

theorem log7 : 1.9458 ≤ log 7 ∧ log 7 ≤ 1.9460 := by
  have h := powlog (a:=306) (b:=109) (p:=2) (q:=7) (by decide) (by decide) (by decide +kernel)
  have g := powlog (a:=135) (b:=379) (p:=7) (q:=2) (by decide) (by decide) (by decide +kernel)
  norm_num at h g
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

theorem log_four_prime_powers (a b c d : ℕ) :
    log ((2 : ℝ)^a * 3^b * 5^c * 7^d) =
      a * log 2 + b * log 3 + c * log 5 + d * log 7 := by
  simp [Real.log_mul, Real.log_pow]

def loW : List (ℕ × ℤ) := [
  (1,-6), (2,6), (3,6), (5,6), (6,-6), (7,6),
  (12,6), (14,-6), (18,6), (20,-6), (24,-6), (28,6),
  (35,-6), (36,-6), (40,6), (42,6), (56,-6), (70,9),
  (72,3), (84,-6), (126,-6), (140,-3), (168,3), (180,6),
  (210,-12), (252,12), (280,-6), (360,-6), (420,9), (504,-6),
  (630,-3), (840,-3), (1260,-9), (2520,-3)]

set_option maxHeartbeats 3000000 in
theorem slopelo : slope loW ≤ -0.9406 := by
  have H : slope loW = (-823/2520)*log 2 + (-17/60)*log 3 + (-13/84)*log 5 + (-19/240)*log 7 := by
    have h6 := log_four_prime_powers 1 1 0 0
    norm_num at h6
    have h12 := log_four_prime_powers 2 1 0 0
    norm_num at h12
    have h14 := log_four_prime_powers 1 0 0 1
    norm_num at h14
    have h18 := log_four_prime_powers 1 2 0 0
    norm_num at h18
    have h20 := log_four_prime_powers 2 0 1 0
    norm_num at h20
    have h24 := log_four_prime_powers 3 1 0 0
    norm_num at h24
    have h28 := log_four_prime_powers 2 0 0 1
    norm_num at h28
    have h35 := log_four_prime_powers 0 0 1 1
    norm_num at h35
    have h36 := log_four_prime_powers 2 2 0 0
    norm_num at h36
    have h40 := log_four_prime_powers 3 0 1 0
    norm_num at h40
    have h42 := log_four_prime_powers 1 1 0 1
    norm_num at h42
    have h56 := log_four_prime_powers 3 0 0 1
    norm_num at h56
    have h70 := log_four_prime_powers 1 0 1 1
    norm_num at h70
    have h72 := log_four_prime_powers 3 2 0 0
    norm_num at h72
    have h84 := log_four_prime_powers 2 1 0 1
    norm_num at h84
    have h126 := log_four_prime_powers 1 2 0 1
    norm_num at h126
    have h140 := log_four_prime_powers 2 0 1 1
    norm_num at h140
    have h168 := log_four_prime_powers 3 1 0 1
    norm_num at h168
    have h180 := log_four_prime_powers 2 2 1 0
    norm_num at h180
    have h210 := log_four_prime_powers 1 1 1 1
    norm_num at h210
    have h252 := log_four_prime_powers 2 2 0 1
    norm_num at h252
    have h280 := log_four_prime_powers 3 0 1 1
    norm_num at h280
    have h360 := log_four_prime_powers 3 2 1 0
    norm_num at h360
    have h420 := log_four_prime_powers 2 1 1 1
    norm_num at h420
    have h504 := log_four_prime_powers 3 2 0 1
    norm_num at h504
    have h630 := log_four_prime_powers 1 2 1 1
    norm_num at h630
    have h840 := log_four_prime_powers 3 1 1 1
    norm_num at h840
    have h1260 := log_four_prime_powers 2 2 1 1
    norm_num at h1260
    have h2520 := log_four_prime_powers 3 2 1 1
    norm_num at h2520
    norm_num [slope,loW,h6,h12,h14,h18,h20,h24,h28,h35,h36,h40,h42,h56,h70,h72,h84,h126,h140,h168,h180,h210,h252,h280,h360,h420,h504,h630,h840,h1260,h2520]
    ring
  rw [H]
  linarith [log5.1, log5.2, log7.1, log7.2, Real.log_two_lt_d9, Real.log_two_gt_d9,
    Real.log_three_lt_d9, Real.log_three_gt_d9]

theorem loW_bound (x : ℝ) (hx : 400000 ≤ x) :
    (realWeights loW).sum (fun m b ↦ b * T (x/m)) ≤ -0.939 * x := by
  have hb : (loW.map (fun d ↦ (d.2:ℚ)/6/d.1)).sum = 0 := by decide +kernel
  have hc : (loW.map (fun d ↦ (d.2:ℝ)/6/d.1)).sum = 0 := by
    have h := congrArg (fun q : ℚ ↦ (q:ℝ)) hb
    simpa only [Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero] using h
  have hd : ∀ d ∈ loW, 0 < d.1 ∧ d.1 ≤ 2520 := by decide +kernel
  have hu := weighted_T_upper loW (by linarith : 1 ≤ x) (fun d h ↦ ⟨(hd d h).1,
    le_trans (by exact_mod_cast (hd d h).2 : (d.1:ℝ) ≤ 2520) (by linarith)⟩) hc
  rw [show weightSum loW = -15 by decide +kernel,
    show weightAbsSum loW = 207 by decide +kernel] at hu
  norm_num at hu
  linarith [frac_log_bound x hx, mul_le_mul_of_nonneg_right slopelo (by linarith : 0 ≤ x)]

def hiW : List (ℕ × ℤ) := [
  (1,6), (2,-6), (3,-6), (5,-6), (6,6), (7,-6),
  (10,6), (12,-6), (14,2), (15,4), (18,-6), (20,-2),
  (21,2), (28,4), (30,-10), (36,12), (40,-4), (42,-4),
  (45,-4), (60,8), (63,-2), (70,-2), (72,-6), (84,2),
  (90,12), (105,-6), (140,6), (168,-4), (180,-12), (210,8),
  (252,-10), (280,-6), (315,4), (360,4), (420,-10), (504,8),
  (630,-8), (840,8), (1260,-2), (2520,-8)]

set_option maxHeartbeats 3000000 in
theorem slopehi : slope hiW ≤ 1.054 := by
  have H : slope hiW = (181/420)*log 2 + (373/1260)*log 3 + (199/1512)*log 5 + (121/1080)*log 7 := by
    have h6 := log_four_prime_powers 1 1 0 0
    norm_num at h6
    have h10 := log_four_prime_powers 1 0 1 0
    norm_num at h10
    have h12 := log_four_prime_powers 2 1 0 0
    norm_num at h12
    have h14 := log_four_prime_powers 1 0 0 1
    norm_num at h14
    have h15 := log_four_prime_powers 0 1 1 0
    norm_num at h15
    have h18 := log_four_prime_powers 1 2 0 0
    norm_num at h18
    have h20 := log_four_prime_powers 2 0 1 0
    norm_num at h20
    have h21 := log_four_prime_powers 0 1 0 1
    norm_num at h21
    have h28 := log_four_prime_powers 2 0 0 1
    norm_num at h28
    have h30 := log_four_prime_powers 1 1 1 0
    norm_num at h30
    have h36 := log_four_prime_powers 2 2 0 0
    norm_num at h36
    have h40 := log_four_prime_powers 3 0 1 0
    norm_num at h40
    have h42 := log_four_prime_powers 1 1 0 1
    norm_num at h42
    have h45 := log_four_prime_powers 0 2 1 0
    norm_num at h45
    have h60 := log_four_prime_powers 2 1 1 0
    norm_num at h60
    have h63 := log_four_prime_powers 0 2 0 1
    norm_num at h63
    have h70 := log_four_prime_powers 1 0 1 1
    norm_num at h70
    have h72 := log_four_prime_powers 3 2 0 0
    norm_num at h72
    have h84 := log_four_prime_powers 2 1 0 1
    norm_num at h84
    have h90 := log_four_prime_powers 1 2 1 0
    norm_num at h90
    have h105 := log_four_prime_powers 0 1 1 1
    norm_num at h105
    have h140 := log_four_prime_powers 2 0 1 1
    norm_num at h140
    have h168 := log_four_prime_powers 3 1 0 1
    norm_num at h168
    have h180 := log_four_prime_powers 2 2 1 0
    norm_num at h180
    have h210 := log_four_prime_powers 1 1 1 1
    norm_num at h210
    have h252 := log_four_prime_powers 2 2 0 1
    norm_num at h252
    have h280 := log_four_prime_powers 3 0 1 1
    norm_num at h280
    have h315 := log_four_prime_powers 0 2 1 1
    norm_num at h315
    have h360 := log_four_prime_powers 3 2 1 0
    norm_num at h360
    have h420 := log_four_prime_powers 2 1 1 1
    norm_num at h420
    have h504 := log_four_prime_powers 3 2 0 1
    norm_num at h504
    have h630 := log_four_prime_powers 1 2 1 1
    norm_num at h630
    have h840 := log_four_prime_powers 3 1 1 1
    norm_num at h840
    have h1260 := log_four_prime_powers 2 2 1 1
    norm_num at h1260
    have h2520 := log_four_prime_powers 3 2 1 1
    norm_num at h2520
    norm_num [slope,hiW,h6,h10,h12,h14,h15,h18,h20,h21,h28,h30,h36,h40,h42,h45,h60,h63,h70,h72,h84,h90,h105,h140,h168,h180,h210,h252,h280,h315,h360,h420,h504,h630,h840,h1260,h2520]
    ring
  rw [H]
  linarith [log5.1, log5.2, log7.1, log7.2, Real.log_two_lt_d9, Real.log_two_gt_d9,
    Real.log_three_lt_d9, Real.log_three_gt_d9]

theorem hiW_bound (x : ℝ) (hx : 400000 ≤ x) :
    (realWeights hiW).sum (fun m b ↦ b * T (x/m)) ≤ 1.0555 * x := by
  have hb : (hiW.map (fun d ↦ (d.2:ℚ)/6/d.1)).sum = 0 := by decide +kernel
  have hc : (hiW.map (fun d ↦ (d.2:ℝ)/6/d.1)).sum = 0 := by
    have h := congrArg (fun q : ℚ ↦ (q:ℝ)) hb
    simpa only [Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero] using h
  have hd : ∀ d ∈ hiW, 0 < d.1 ∧ d.1 ≤ 2520 := by decide +kernel
  have hu := weighted_T_upper hiW (by linarith : 1 ≤ x) (fun d h ↦ ⟨(hd d h).1,
    le_trans (by exact_mod_cast (hd d h).2 : (d.1:ℝ) ≤ 2520) (by linarith)⟩) hc
  rw [show weightSum hiW = -34 by decide +kernel,
    show weightAbsSum hiW = 238 by decide +kernel] at hu
  norm_num at hu
  linarith [frac_log_bound x hx, mul_le_mul_of_nonneg_right slopehi (by linarith : 0 ≤ x)]

end Prime373

namespace Prime373
open Real Finsupp Finset Chebyshev

def full (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
 | 0 => f a
 | n+1 => full f a n && full f (a+2^n) n

theorem full_sound {f a k} (h : full f a k = true) {n : ℕ} (ha : a ≤ n)
    (hb : n < a + 2^k) : f n = true := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hb
    rw [show n = a by omega]
    exact h
  | succ k ih =>
    rw [full, Bool.and_eq_true] at h
    rw [pow_succ] at hb
    by_cases b : n < a + 2^k
    · exact ih h.1 ha b
    · exact ih h.2 (by omega) (by omega)

def row (n : ℕ) : Bool :=
  decide (-6 ≤ floorNumerator loW n) &&
    decide ((if 0 < n ∧ n < 500 then 6 else 0) ≤ floorNumerator hiW n)

def loleft (n : ℕ) : ℕ :=
  6 * (n / 1) +
  6 * (n / 6) +
  6 * (n / 14) +
  6 * (n / 20) +
  6 * (n / 24) +
  6 * (n / 35) +
  6 * (n / 36) +
  6 * (n / 56) +
  6 * (n / 84) +
  6 * (n / 126) +
  3 * (n / 140) +
  12 * (n / 210) +
  6 * (n / 280) +
  6 * (n / 360) +
  6 * (n / 504) +
  3 * (n / 630) +
  3 * (n / 840) +
  9 * (n / 1260) +
  3 * (n / 2520)

def loright (n : ℕ) : ℕ :=
  6 * (n / 2) +
  6 * (n / 3) +
  6 * (n / 5) +
  6 * (n / 7) +
  6 * (n / 12) +
  6 * (n / 18) +
  6 * (n / 28) +
  6 * (n / 40) +
  6 * (n / 42) +
  9 * (n / 70) +
  3 * (n / 72) +
  3 * (n / 168) +
  6 * (n / 180) +
  12 * (n / 252) +
  9 * (n / 420)

set_option maxHeartbeats 2000000 in
theorem lo_unpack (n : ℕ) :
    floorNumerator loW n = (loright n : ℤ) - (loleft n : ℤ) := by
  simp only [floorNumerator, loW, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    loright, loleft, Int.natCast_add, Int.natCast_mul]
  omega

def hileft (n : ℕ) : ℕ :=
  6 * (n / 2) +
  6 * (n / 3) +
  6 * (n / 5) +
  6 * (n / 7) +
  6 * (n / 12) +
  6 * (n / 18) +
  2 * (n / 20) +
  10 * (n / 30) +
  4 * (n / 40) +
  4 * (n / 42) +
  4 * (n / 45) +
  2 * (n / 63) +
  2 * (n / 70) +
  6 * (n / 72) +
  6 * (n / 105) +
  4 * (n / 168) +
  12 * (n / 180) +
  10 * (n / 252) +
  6 * (n / 280) +
  10 * (n / 420) +
  8 * (n / 630) +
  2 * (n / 1260) +
  8 * (n / 2520)

def hiright (n : ℕ) : ℕ :=
  6 * (n / 1) +
  6 * (n / 6) +
  6 * (n / 10) +
  2 * (n / 14) +
  4 * (n / 15) +
  2 * (n / 21) +
  4 * (n / 28) +
  12 * (n / 36) +
  8 * (n / 60) +
  2 * (n / 84) +
  12 * (n / 90) +
  6 * (n / 140) +
  8 * (n / 210) +
  4 * (n / 315) +
  4 * (n / 360) +
  8 * (n / 504) +
  8 * (n / 840)

set_option maxHeartbeats 2000000 in
theorem hi_unpack (n : ℕ) :
    floorNumerator hiW n = (hiright n : ℤ) - (hileft n : ℤ) := by
  simp only [floorNumerator, hiW, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    hiright, hileft, Int.natCast_add, Int.natCast_mul]
  omega

def quickrow (n : ℕ) : Bool :=
  Nat.ble (loleft n) (Nat.add 6 (loright n)) &&
    Nat.ble (Nat.add (if 0 < n ∧ n < 500 then 6 else 0) (hileft n)) (hiright n)

theorem unpack {n : ℕ} (h : quickrow n = true) : row n = true := by
  simp only [quickrow, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, lo_unpack, hi_unpack]
  split_ifs at * <;> omega

set_option maxHeartbeats 10000000 in
theorem rows : ∀ n < 2520, row n = true := by
  intro n hn
  apply unpack
  by_cases q0 : n < 256
  · have h : full quickrow 0 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q256 : n < 512
  · have h : full quickrow 256 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q512 : n < 768
  · have h : full quickrow 512 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q768 : n < 1024
  · have h : full quickrow 768 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q1024 : n < 1280
  · have h : full quickrow 1024 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q1280 : n < 1536
  · have h : full quickrow 1280 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q1536 : n < 1792
  · have h : full quickrow 1536 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q1792 : n < 2048
  · have h : full quickrow 1792 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q2048 : n < 2304
  · have h : full quickrow 2048 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  by_cases q2304 : n < 2560
  · have h : full quickrow 2304 8 = true := by decide +kernel
    exact full_sound h (by omega) (by norm_num; omega)
  omega

theorem psi_low {x : ℝ} (hx : 400000 ≤ x) : 0.939*x ≤ psi x := by
  have hm : ∀ t, -1 ≤ E (realWeights loW) t := by
    intro t
    rw [E_realWeights, floorNumerator_mod_period loW (by decide : 0 < 2520)
      (by decide +kernel) (by decide +kernel)]
    have h := rows _ (Nat.mod_lt ⌊t⌋₊ (by decide : 0 < 2520))
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
    have he : (-6:ℝ) ≤ floorNumerator loW (⌊t⌋₊%2520) := by exact_mod_cast h.1
    linarith
  have hu := neg_weight_below (by linarith : 0 < x) hm
  linarith [loW_bound x hx]

theorem psi_high {x : ℝ} (hx : 400000 ≤ x) :
    psi x ≤ 1.0555*x + psi (x/500) := by
  have hm : ∀ t, 0 ≤ E (realWeights hiW) t := by
    intro t
    rw [E_realWeights, floorNumerator_mod_period hiW (by decide : 0 < 2520)
      (by decide +kernel) (by decide +kernel)]
    have h := rows _ (Nat.mod_lt ⌊t⌋₊ (by decide : 0 < 2520))
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
    have he : (0:ℤ) ≤ floorNumerator hiW (⌊t⌋₊%2520) := by split_ifs at h <;> omega
    exact div_nonneg (by exact_mod_cast he) (by norm_num)
  have h1 : ∀ y ∈ Set.Ico (1:ℝ) 500, 1 ≤ E (realWeights hiW) y := by
    intro y hy
    have hl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy.1)
    have hh : ⌊y⌋₊ < 500 := (Nat.floor_lt (by linarith [hy.1] : 0 ≤ y)).mpr hy.2
    have h := rows _ (by omega : ⌊y⌋₊ < 2520)
    simp only [row, Bool.and_eq_true, decide_eq_true_eq, if_pos (show 0 < ⌊y⌋₊ ∧ _ from
      ⟨hl, hh⟩)] at h
    rw [E_realWeights]
    have he : (6:ℝ) ≤ floorNumerator hiW ⌊y⌋₊ := by exact_mod_cast h.2
    linarith
  have hu := psi_diff_le_weighted (by norm_num : (1:ℝ) ≤ 500) (by linarith : 0 < x)
    (fun y _ ↦ hm y) h1
  linarith [hiW_bound x hx]

end Prime373

namespace Prime373
open Real Finset Chebyshev

theorem lg4 : log 4 ≤ 1.4 := by
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  linarith [log_two_lt_d9]

theorem psi_two {x : ℝ} (hx : 700 ≤ x) : psi x ≤ 2*x := by
  have h0 : 0 < x := by linarith
  have hs : 26 ≤ √x := (Real.le_sqrt (by norm_num) h0.le).mpr (by linarith)
  have hp : 0 < √x := by linarith
  have hl : log 26 ≤ 3.5 := by
    have h : log 26 ≤ log (2^5) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have hr := log_le_sub_one_of_pos (show 0 < √x/26 by positivity)
  rw [log_div hp.ne' (by norm_num), log_sqrt h0.le] at hr
  have hlx : log x ≤ 0.3 * √x := by linarith
  nlinarith [psi_le (show 1 ≤ x by linarith), sq_sqrt h0.le,
    mul_le_mul_of_nonneg_left hlx hp.le, mul_le_mul_of_nonneg_right lg4 h0.le]

theorem theta_high {x : ℝ} (hx : 400000 ≤ x) : theta x ≤ 1.06*x := by
  linarith [theta_le_psi x, psi_high hx, psi_two (show 700 ≤ x/500 by linarith)]

theorem theta_low {x : ℝ} (hx : 500000 ≤ x) : 0.933*x ≤ theta x := by
  have h0 : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hs : 700 ≤ √x := (Real.le_sqrt (by norm_num) h0.le).mpr (by linarith)
  have ht : 8 ≤ x ^ (1/6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (show (0:ℝ) < 6 by norm_num),
      ← Real.rpow_mul h0.le, show (1/6:ℝ)*6=1 by norm_num, Real.rpow_one,
      show (6:ℝ)=(6:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
    linarith
  have ht' : 8 * x ^ (3:ℝ)⁻¹ ≤ √x := by
    rw [sqrt_eq_rpow, show (1 / 2:ℝ) = 1 / 6 + 3⁻¹ by norm_num, rpow_add h0]
    gcongr
  have hb : psi (x ^ (3:ℝ)⁻¹) ≤ 5.4 * x ^ (3:ℝ)⁻¹ := by
    refine (psi_le_const_mul_self (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [lg4]) (by positivity)
  have hu := psi_sub_theta_le_psi_add_psi_add_psi x
  rw [← one_div, ← sqrt_eq_rpow] at hu
  have he : psi (x ^ (5:ℝ)⁻¹) ≤ psi (x ^ (3:ℝ)⁻¹) :=
    psi_mono (rpow_le_rpow_of_exponent_le h1 (by norm_num))
  linarith [psi_two hs, psi_low (show 400000 ≤ x by linarith),
    (show 700 * √x ≤ x by nlinarith [sq_sqrt h0.le])]

end Prime373

namespace Prime373
noncomputable section
open Real Finset Chebyshev

def scale (x : ℝ) : ℝ := (x / 3200000) ^ (1/20:ℝ)
def exceptional (x : ℝ) : ℝ := 2100 * scale x ^ 10

theorem scale_ge {x : ℝ} (hx : 3200000 ≤ x) : 1 ≤ scale x :=
  Real.one_le_rpow (by linarith : 1 ≤ x/3200000) (by norm_num)

theorem scale_pow {x : ℝ} (hx : 3200000 ≤ x) : 3200000 * scale x ^ 20 = x := by
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x/3200000)]
  norm_num
  ring

theorem log_lo {x : ℝ} (hx : 3200000 ≤ x) : 14.95 ≤ log x := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^10*5^5)
    (show (2:ℝ)^10*5^5 ≤ x by norm_num; linarith)
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9, log5.1]

theorem log_hi {x : ℝ} (hx : 3200000 ≤ x) : log x ≤ 15 * scale x ^ 6 := by
  have hp := scale_ge hx
  have hp0 : 0 < scale x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < scale x ^ 6 by positivity)
  rw [log_pow] at h
  have he : log x = log (2^10*5^5) + 20 * log (scale x) := by
    nth_rw 1 [← scale_pow hx]
    rw [log_mul (by norm_num) (by positivity), log_pow]
    norm_num
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at he
  norm_num at he h
  linarith [log_two_lt_d9, log5.2, one_le_pow₀ hp (n := 6)]

def band (a b : ℝ) : Finset ℕ := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊

theorem mem_band {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ band a b ↔ p.Prime ∧ a < p ∧ (p:ℝ) ≤ b := by
  rw [band, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff hb,
    Nat.le_floor_iff ha]
  grind

theorem band_sum {a b : ℝ} (h : a ≤ b) :
    ∑ p ∈ band a b, log p = theta b - theta a := by
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, eq_sub_iff_add_eq]
  refine Finset.sum_sdiff ?_
  intro p hp
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.floor_mono h), hp⟩

end
end Prime373

namespace Sieve373
open Real Finset
noncomputable section

theorem spread (S : Finset ℕ) {a b : ℝ} {q : ℕ} (hp : 0 < q) (hab : a ≤ b)
    (hb : ∀ z ∈ S, a ≤ z ∧ (z:ℝ) ≤ b)
    (hq : ∀ z ∈ S, ∀ w ∈ S, z < w → z + q ≤ w) :
    (#S:ℝ) ≤ (b-a)/q + 1 := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    have : 0 ≤ b-a := sub_nonneg.mpr hab
    positivity
  let z := S.min' h
  have hz : z ∈ S := min'_mem S h
  have hz₀ := hb z hz
  have hq' : (0:ℝ) < q := by positivity
  have hz' : ∀ w ∈ S.erase z, (z:ℝ)+q ≤ w ∧ (w:ℝ) ≤ b := by
    intro w hw
    obtain ⟨ne,hm⟩ := mem_erase.mp hw
    exact ⟨by exact_mod_cast hq z hz w hm (lt_of_le_of_ne (min'_le _ _ hm) ne.symm), (hb w hm).2⟩
  rw [← card_erase_add_one hz, Nat.cast_add, Nat.cast_one]
  by_cases hl : (z:ℝ)+q ≤ b
  · have ht := ih (S.erase z) (erase_ssubset hz) hl hz'
      (fun u hu v hv ↦ hq u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
    have hs := (le_div_iff₀ hq').mp (show (#(S.erase z) : ℝ) - 1 ≤
        (b - (z + q))/q by linarith)
    exact add_le_add ((le_div_iff₀ hq').mpr (by linarith)) le_rfl
  · have he : S.erase z = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦
      hl ((hz' w hw).1.trans (hz' w hw).2)
    rw [he, card_empty, Nat.cast_zero]
    exact add_le_add (div_nonneg (by linarith) hq'.le) le_rfl

def strip (a b : ℝ) (q r : ℕ) : Finset ℕ :=
  (Icc 0 ⌊b⌋₊).filter fun t ↦ a < t ∧ (t:ℝ) < b ∧ Nat.ModEq q t r

theorem in_strip {a b : ℝ} {q r t : ℕ} :
    t ∈ strip a b q r ↔ a < t ∧ (t:ℝ) < b ∧ Nat.ModEq q t r := by
  rw [strip, mem_filter]
  exact and_iff_right_of_imp fun h ↦ mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor h.2.1.le⟩

theorem same_mod {q r : ℕ} {a b : ℝ} {S : Finset ℕ} (hp : 0 < q) (hab : a ≤ b)
    (hb : ∀ z ∈ S, a ≤ z ∧ (z:ℝ) ≤ b ∧ Nat.ModEq q z r) :
    (#S:ℝ) ≤ (b-a)/q + 1 := by
  apply spread S hp hab (fun z hz ↦ ⟨(hb z hz).1, (hb z hz).2.1⟩)
  intro z hz w hw hzw
  have hd : q ∣ w - z := ((hb z hz).2.2.trans (hb w hw).2.2.symm).dvd'
  have := Nat.le_of_dvd (by omega : 0 < w-z) hd
  omega

theorem edge (a : ℝ) (ha : 0 ≤ a) (q r : ℕ) (hq : 0 < q) :
    ∃ t : ℕ, a < t ∧ (t:ℝ) ≤ a + q ∧ Nat.ModEq q t r := by
  let n := ⌊a⌋₊+1
  let v := r+n*q
  have hn : n ≤ v := by
    have := Nat.mul_le_mul_left n hq
    dsimp [v]
    omega
  have hu : ((v-n)%q : ℕ) + 1 ≤ q := Nat.mod_lt _ hq
  refine ⟨n+(v-n)%q, ?_, ?_, ?_⟩
  · have h : a < n := by simpa [n] using Nat.lt_floor_add_one a
    push_cast
    exact h.trans_le (le_add_of_nonneg_right (by positivity))
  · have : (((v-n)%q : ℕ):ℝ)+1 ≤ q := by exact_mod_cast hu
    dsimp only [n] at *
    push_cast
    linarith [Nat.floor_le ha]
  · have e : Nat.ModEq q ((v-n)%q) (v-n) := Nat.mod_mod _ _
    have h := e.add_left n
    rw [Nat.add_sub_of_le hn] at h
    exact h.trans (Nat.add_mul_modulus_modEq_iff.mpr Nat.ModEq.rfl)

theorem strip_count {a b : ℝ} {q r : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) :
    |(#(strip a b q r):ℝ) - (b-a)/q| ≤ 1 := by
  let S := strip a b q r
  rw [abs_le]
  constructor
  · by_contra! hl
    have he : ((#S:ℝ)+1)*q < b-a :=
      (lt_div_iff₀ (by positivity : (0:ℝ) < q)).mp (by dsimp [S]; linarith)
    obtain ⟨t,ht,hu,hm⟩ := edge a ha q r hq
    have hc : #(range (#S+1)) ≤ #S := by
      refine card_le_card_of_injOn (fun j ↦ t+j*q) ?_ ?_
      · intro j hj
        have hj' : j ≤ #S := Nat.le_of_lt_succ (mem_range.mp hj)
        apply in_strip.mpr
        refine ⟨?_, ?_, Nat.add_mul_modulus_modEq_iff.mpr hm⟩
        · push_cast
          exact ht.trans_le (le_add_of_nonneg_right (by positivity))
        · have : (j:ℝ)*q ≤ #S*q := by exact_mod_cast Nat.mul_le_mul_right q hj'
          push_cast
          linarith
      · intro i _ j _ he'
        exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he')
    rw [card_range] at hc
    omega
  · exact sub_le_iff_le_add'.mpr (same_mod hq hab (r := r) fun z hz ↦
      ⟨(in_strip.mp hz).1.le,(in_strip.mp hz).2.1.le,(in_strip.mp hz).2.2⟩)

theorem strip_mul {a b : ℝ} {q r d : ℕ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hq : 0 < q) (hd : 0 < d) (hc : Nat.Coprime q d) :
    |(#{t ∈ strip a b q r | d ∣ t}:ℝ) - (b-a)/q/d| ≤ 1 := by
  let v := Nat.chineseRemainder hc r 0
  have hh : {t ∈ strip a b q r | d ∣ t} = strip a b (q*d) v := by
    ext t
    rw [mem_filter, in_strip, in_strip, ← Nat.modEq_and_modEq_iff_modEq_mul hc,
      ← Nat.modEq_zero_iff_dvd]
    have he : Nat.ModEq q v r := v.property.1
    have hf : Nat.ModEq d v 0 := v.property.2
    exact ⟨fun ⟨⟨h,g,hq⟩,hd⟩ ↦ ⟨h,g,hq.trans he.symm,hd.trans hf.symm⟩,
      fun ⟨h,g,hq,hd⟩ ↦ ⟨⟨h,g,hq.trans he⟩,hd.trans hf⟩⟩
  rw [hh, div_div, ← Nat.cast_mul]
  exact strip_count ha hab (by positivity)

end
end Sieve373

namespace Sieve373
open Finset
noncomputable section

def GoodPrimes (P : Finset ℕ) (q : ℕ) : Prop :=
  ∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime q p

theorem GoodPrimes.sub {P Q : Finset ℕ} {q : ℕ} (h : GoodPrimes P q) (hs : Q ⊆ P) :
    GoodPrimes Q q := fun p hp ↦ h p (hs hp)

theorem GoodPrimes.pos {P : Finset ℕ} {q : ℕ} (h : GoodPrimes P q) : 0 < ∏ p ∈ P, p :=
  Finset.prod_pos fun p hp ↦ (h p hp).1.pos

theorem GoodPrimes.cp {P : Finset ℕ} {q : ℕ} (h : GoodPrimes P q) :
    Nat.Coprime q (∏ p ∈ P, p) := Nat.Coprime.prod_right fun p hp ↦ (h p hp).2

def wt (p : ℕ) := 1 / ((p:ℝ)-1)
def R (P : Finset ℕ) := ∏ p ∈ P, (1 + wt p)
def C (P : Finset ℕ) := ∏ p ∈ P, (1 + wt p / p)

theorem wt_pos {p : ℕ} (h : p.Prime) : 0 < wt p := by
  have : (1:ℝ) < p := by exact_mod_cast h.one_lt
  unfold wt
  exact one_div_pos.mpr (sub_pos.mpr this)

theorem wt_val {p : ℕ} (h : p.Prime) : 1 + wt p = p / ((p:ℝ)-1) := by
  have hp : (1:ℝ) < p := by exact_mod_cast h.one_lt
  unfold wt
  field_simp [sub_ne_zero.mpr hp.ne']
  ring

theorem R_ge {P : Finset ℕ} {q : ℕ} (h : GoodPrimes P q) : 1 ≤ R P :=
  Finset.one_le_prod fun p hp ↦ le_add_of_nonneg_right (wt_pos (h p hp).1).le

theorem C_ge {P : Finset ℕ} {q : ℕ} (h : GoodPrimes P q) : 1 ≤ C P :=
  Finset.one_le_prod fun p hp ↦ le_add_of_nonneg_right (div_nonneg (wt_pos (h p hp).1).le
    (Nat.cast_nonneg p))

/- The following inclusion-exclusion calculation generalizes the weighted sieve
in lefttosolve2/open-math-agents, proofs/oeis-a333111.lean, to arbitrary moduli. -/
theorem contribution {Q : Finset ℕ} {q : ℕ} (hq : GoodPrimes Q q)
    (w : ℕ → ℝ) (S : Finset ℕ) :
    ∑ j ∈ S, ∏ p ∈ Q, (if p ∣ j then w p else 0) =
    (#{j ∈ S | (∏ p ∈ Q, p) ∣ j} : ℝ) * ∏ p ∈ Q, w p := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  have hi : (∀ p ∈ Q, p ∣ j) ↔ (∏ p ∈ Q, p) ∣ j :=
    ⟨fun h ↦ prod_primes_dvd _ (fun p hp ↦ (hq p hp).1.prime) h,
     fun h p hp ↦ (dvd_prod_of_mem (fun x ↦ x) hp).trans h⟩
  rw [prod_ite_zero]
  simp only [hi]

theorem sieve_weight {a b : ℝ} {q r : ℕ} {P : Finset ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) (hp : GoodPrimes P q)
    (w : ℕ → ℝ) (hw : ∀ p ∈ P, |w p| ≤ 1) :
    |(∑ j ∈ strip a b q r, ∏ p ∈ P, (1 + if p ∣ j then w p else 0)) -
      (b-a)/q * ∏ p ∈ P, (1 + w p / p)| ≤ (2 : ℝ)^#P := by
  simp only [prod_one_add]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : (2 : ℝ)^#P = ∑ _ ∈ P.powerset, (1 : ℝ) := by simp
  rw [hc]
  refine sum_le_sum fun Q hQ ↦ ?_
  have hs := mem_powerset.mp hQ
  have h := hp.sub hs
  have h₁ : |∏ p ∈ Q, w p| ≤ 1 := by
    rw [Finset.abs_prod]
    exact prod_le_one (fun p _ ↦ abs_nonneg _) (fun p hh ↦ hw p (hs hh))
  have h₂ := strip_mul (r := r) ha hab hq h.pos h.cp
  rw [contribution h w, prod_div_distrib, ← Nat.cast_prod]
  rw [show (b-a)/q * ((∏ p ∈ Q, w p) / ↑(∏ p ∈ Q, p)) =
      ((b-a)/q / ↑(∏ p ∈ Q, p)) * ∏ p ∈ Q, w p by ring,
      ← sub_mul, abs_mul]
  exact mul_le_one₀ h₂ (abs_nonneg _) h₁

def sift (P : Finset ℕ) (S : Finset ℕ) := S.filter fun j ↦ ∀ p ∈ P, ¬p ∣ j

theorem sift_count {a b : ℝ} {q r : ℕ} {P : Finset ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) (hp : GoodPrimes P q) :
    (b-a)/q ≤ R P * ((#(sift P (strip a b q r)) : ℝ) + 2^#P) := by
  have h := sieve_weight (r := r) ha hab hq hp (fun _ ↦ -1) (by simp)
  have h₀ (j : ℕ) :
      (∏ p ∈ P, ((1 : ℝ) + if p ∣ j then -1 else 0)) =
        if ∀ p ∈ P, ¬p ∣ j then 1 else 0 := by
    rw [← prod_const_one (s := P), ← prod_ite_zero]
    refine prod_congr rfl fun p _ ↦ ?_
    by_cases hd : p ∣ j <;> simp [hd]
  simp only [h₀, sum_boole, neg_div, ← sub_eq_add_neg] at h
  have hu : (b-a)/q * (∏ p ∈ P, (1 - 1 / (p:ℝ))) ≤
      (#(sift P (strip a b q r)) : ℝ) + 2^#P := by
    unfold sift
    linarith [(abs_le.mp h).1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by linarith [R_ge hp] : 0 ≤ R P))
  rw [mul_left_comm, R, ← prod_mul_distrib]
  nth_rw 1 [← mul_one ((b-a)/q)]
  congr 1
  symm
  refine Finset.prod_eq_one fun p hmem ↦ ?_
  have ht := (hp p hmem).1
  have hgt : (1:ℝ) < p := by exact_mod_cast ht.one_lt
  have hpos : (0:ℝ) < p := by linarith
  rw [wt_val ht]
  field_simp [sub_ne_zero.mpr hgt.ne']

end
end Sieve373

namespace Sieve373
open Finset Real
noncomputable section

def cut (P : Finset ℕ) (n : ℕ) := P.filter fun p ↦ p ∣ n
def den (Q : Finset ℕ) := ∏ p ∈ Q, p
def coeff (Q : Finset ℕ) := ∏ p ∈ Q, wt p

theorem den_factors {q : ℕ} {P : Finset ℕ} (hp : GoodPrimes P q) :
    (den P).primeFactors = P := Nat.primeFactors_prod fun p h ↦ (hp p h).1

theorem coeff_pos {q : ℕ} {P : Finset ℕ} (hp : GoodPrimes P q) : 0 < coeff P :=
  prod_pos fun p h ↦ wt_pos (hp p h).1

theorem coeff_eq {q : ℕ} {P : Finset ℕ} (hp : GoodPrimes P q) :
    coeff P = R P / den P := by
  rw [R, den, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun p h ↦ ?_
  have ht := (hp p h).1
  have hg : (1:ℝ) < p := by exact_mod_cast ht.one_lt
  have h0 : (0:ℝ) < p := by linarith
  rw [wt_val ht, wt]
  field_simp [sub_ne_zero.mpr hg.ne']

theorem den_cut {q : ℕ} {P Q : Finset ℕ} (hp : GoodPrimes P q) (hs : Q ⊆ P) :
    cut P (den Q) = Q := by
  ext p
  rw [cut, mem_filter]
  constructor
  · rintro ⟨h,hd⟩
    have he := Nat.mem_primeFactors.mpr ⟨(hp p h).1,hd,(hp.sub hs).pos.ne'⟩
    rwa [den_factors (hp.sub hs)] at he
  · intro h
    exact ⟨hs h, dvd_prod_of_mem (fun x ↦ x) h⟩

theorem R_expand {q : ℕ} {P : Finset ℕ} (hp : GoodPrimes P q) (n : ℕ) :
    R (cut P n) = ∑ Q ∈ P.powerset, if den Q ∣ n then coeff Q else 0 := by
  have h (p : ℕ) : (if p ∣ n then 1 + wt p else 1) =
      1 + (if p ∣ n then wt p else 0) := by split <;> simp
  rw [cut, R, prod_filter]
  simp only [h, prod_one_add]
  refine sum_congr rfl fun Q hQ ↦ ?_
  have hq := hp.sub (mem_powerset.mp hQ)
  have hi : (∀ p ∈ Q, p ∣ n) ↔ den Q ∣ n :=
    ⟨fun hd ↦ prod_primes_dvd _ (fun p hh ↦ (hq p hh).1.prime) hd,
     fun hd p hh ↦ (dvd_prod_of_mem (fun x ↦ x) hh).trans hd⟩
  rw [prod_ite_zero]
  simp only [hi,coeff]

theorem C_expand (P : Finset ℕ) : C P = ∑ Q ∈ P.powerset, coeff Q / den Q := by
  simp only [C, coeff, den, prod_one_add, prod_div_distrib, Nat.cast_prod]

theorem inj_sum {ι : Type} (S : Finset ι) (T : Finset ℕ) (f : ι → ℕ) (g : ℕ → ℝ)
    (hn : ∀ n ∈ T, 0 ≤ g n) (hs : ∀ i ∈ S, f i ∈ T)
    (hi : Set.InjOn f S) : ∑ i ∈ S, g (f i) ≤ ∑ n ∈ T, g n := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hs) fun n h _ ↦ hn n h

theorem harmonic_mul (X d : ℕ) (hd : 0 < d) :
    ∑ n ∈ Icc 1 X with d ∣ n, (1 / (n:ℝ)) ≤ (1 + log X)/d := by
  let S := (Icc 1 X).filter fun n ↦ d ∣ n
  have hm (n : ℕ) (h : n ∈ S) : d * (n/d) = n := Nat.mul_div_cancel' (mem_filter.mp h).2
  have hs (n : ℕ) (h : n ∈ S) : n/d ∈ Icc 1 X := by
    obtain ⟨hn,hx⟩ := mem_Icc.mp (mem_filter.mp h).1
    refine mem_Icc.mpr ⟨?_, (Nat.div_le_self n d).trans hx⟩
    exact Nat.div_pos (Nat.le_of_dvd hn (mem_filter.mp h).2) hd
  have hi : Set.InjOn (fun n ↦ n/d) S := by
    intro n hn k hk he
    have hh := hm n hn
    dsimp at he
    rwa [he, hm k hk, eq_comm] at hh
  have hu := inj_sum S (Icc 1 X) (fun n ↦ n/d) (fun n ↦ 1/(n:ℝ))
    (fun n _ ↦ by positivity) hs hi
  have hh : ∑ n ∈ Icc 1 X, 1/(n:ℝ) ≤ 1 + log X := by
    simpa [harmonic_eq_sum_Icc, one_div] using harmonic_le_one_add_log X
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hu.trans hh) (by positivity : (0:ℝ) ≤ d))
  rw [sum_div]
  refine sum_congr rfl fun n h ↦ ?_
  rw [div_div, mul_comm, ← Nat.cast_mul, hm n h]

theorem harmonic_R {q : ℕ} {P : Finset ℕ} (hp : GoodPrimes P q) (X : ℕ) :
    ∑ n ∈ Icc 1 X, R (cut P n) / n ≤ C P * (1 + log X) := by
  simp only [R_expand hp, C_expand, Finset.sum_div]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun Q hQ ↦ ?_
  have hq := hp.sub (mem_powerset.mp hQ)
  have hu := mul_le_mul_of_nonneg_left (harmonic_mul X (den Q) hq.pos) (coeff_pos hq).le
  rw [mul_sum, sum_filter] at hu
  simp only [ite_div, zero_div, mul_one_div] at hu ⊢
  exact hu.trans_eq (by ring)

theorem discrepancy {q : ℕ} {P : Finset ℕ} (hp : GoodPrimes P q) (X : ℕ) :
    ∑ Q ∈ P.powerset, (if den Q ≤ X then coeff Q else 0) ≤ C P * (1 + log X) := by
  let S := P.powerset.filter fun Q ↦ den Q ≤ X
  have hs (Q) (h : Q ∈ S) := mem_powerset.mp (mem_filter.mp h).1
  have hm (Q) (h : Q ∈ S) : den Q ∈ Icc 1 X :=
    mem_Icc.mpr ⟨(hp.sub (hs Q h)).pos,(mem_filter.mp h).2⟩
  have hi : Set.InjOn den S := by
    intro Q hQ T hT he
    rw [← den_factors (hp.sub (hs Q hQ)), he, den_factors (hp.sub (hs T hT))]
  rw [← sum_filter]
  refine le_trans ?_ (harmonic_R hp X)
  refine le_trans (le_of_eq ?_) (inj_sum S (Icc 1 X) den (fun n ↦ R (cut P n) / n) ?_ hm hi)
  · refine sum_congr rfl fun Q hQ ↦ ?_
    rw [den_cut hp (hs Q hQ), coeff_eq (hp.sub (hs Q hQ))]
  · intro n hn
    have h := R_ge (hp.sub (filter_subset (fun p ↦ p ∣ n) P))
    exact div_nonneg (zero_le_one.trans h) (by positivity)

end
end Sieve373
namespace Sieve373
open Finset Real
noncomputable section

theorem weighted {q r X : ℕ} {a b : ℝ} {P S : Finset ℕ}
    (hq : 0 < q) (hp : GoodPrimes P q) (hab : a ≤ b)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ X ∧ a ≤ n ∧ (n:ℝ) ≤ b ∧ Nat.ModEq q n r) :
    ∑ n ∈ S, R (cut P n) ≤ C P * ((b-a)/q + 1 + log X) := by
  have hq' : 0 ≤ (b-a)/q := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  rw [add_assoc, mul_add, mul_comm (C P) ((b-a)/q)]
  refine le_trans ?_ (add_le_add le_rfl (discrepancy hp X))
  simp only [R_expand hp, C_expand, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun Q hQ ↦ ?_
  have h := hp.sub (mem_powerset.mp hQ)
  have hd : 0 < den Q := h.pos
  have hc := coeff_pos h
  let T := S.filter fun n ↦ den Q ∣ n
  have ht : ∑ n ∈ S, (if den Q ∣ n then coeff Q else 0) = (#T:ℝ) * coeff Q := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [ht]
  by_cases e : den Q ≤ X
  · rw [if_pos e]
    let v := Nat.chineseRemainder h.cp r 0
    have hu : (#T:ℝ) ≤ (b-a)/(q*(den Q:ℝ)) + 1 := by
      rw [← Nat.cast_mul]
      refine same_mod (r := v.val) (by positivity) hab ?_
      intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      obtain ⟨_,_,hl,hu,hm⟩ := hs n h₁
      exact ⟨hl,hu,Nat.chineseRemainder_modEq_unique h.cp hm (Nat.modEq_zero_iff_dvd.mpr h₂)⟩
    exact (mul_le_mul_of_nonneg_right hu hc.le).trans_eq (by ring)
  · rw [if_neg e]
    have ht0 : T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      exact e ((Nat.le_of_dvd (hs n h₁).1 h₂).trans (hs n h₁).2.1)
    rw [ht0, card_empty, Nat.cast_zero, zero_mul]
    positivity

theorem C_tail {P : Finset ℕ} {k : ℕ} (hk : 3 ≤ k) (h : ∀ p ∈ P, k ≤ p) :
    C P ≤ 1 + 1 / ((k:ℝ)-2) := by
  induction P using Finset.strongInductionOn generalizing k with
  | _ P ih =>
  have hk' : (2:ℝ) < k := by exact_mod_cast hk
  rcases P.eq_empty_or_nonempty with he | he
  · rw [he, C, prod_empty]
    exact le_add_of_nonneg_right (one_div_pos.mpr (sub_pos.mpr hk')).le
  let p := P.min' he
  have hp : p ∈ P := min'_mem P he
  have hpk := h p hp
  have hpk' : (k:ℝ) ≤ p := by exact_mod_cast hpk
  have ht := ih (P.erase p) (erase_ssubset hp) (show 3 ≤ p+1 by omega)
    (fun i hi ↦ lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hi)) (mem_erase.mp hi).1.symm)
  push_cast at ht
  have hg : 0 < (p:ℝ) - 1 := by linarith
  have hg' : 0 < (p:ℝ) - 2 := by linarith
  have hp' : 0 < (p:ℝ) := by linarith
  calc
    C P = (1 + wt p / p) * C (P.erase p) := by rw [C, C, mul_prod_erase P (fun t ↦ 1 + wt t / t) hp]
    _ ≤ (1 + wt p / p) * (1 + 1 / ((p:ℝ)+1-2)) := by
      exact mul_le_mul_of_nonneg_left ht (by unfold wt; positivity)
    _ ≤ 1 + 1 / ((p:ℝ)-2) := by
      rw [show (p:ℝ)+1-2 = p-1 by ring, wt]
      field_simp
      nlinarith
    _ ≤ 1 + 1 / ((k:ℝ)-2) := by
      have : 0 < (k:ℝ) - 2 := by linarith
      gcongr

def small : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179}

theorem mem_small : ∀ p < 181, 3 < p → Nat.Prime p → p ∈ small := by decide +kernel
theorem primes_small : ∀ p ∈ small, Nat.Prime p := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem C_bound {P : Finset ℕ} (h : ∀ p ∈ P, Nat.Prime p ∧ 3 < p) : C P ≤ 1.116 := by
  have hx : C small ≤ 1.1097 := by norm_num [C, small, wt]
  have he : C (P.filter fun p ↦ p < 181) ≤ C small := by
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_small p hp' (h p hp).2 (h p hp).1
    · intro p hp
      have ht := wt_pos (h p (mem_filter.mp hp).1).1
      positivity
    · intro p hp _
      have ht := wt_pos (primes_small p hp)
      exact le_add_of_nonneg_right (by positivity)
  have hg := C_tail (P := P.filter fun p ↦ ¬p < 181) (by decide : 3 ≤ 181)
    (fun p hp ↦ le_of_not_gt (mem_filter.mp hp).2)
  have h0 : 0 ≤ C (P.filter fun p ↦ ¬p < 181) := by
    unfold C
    apply Finset.prod_nonneg
    intro p hp
    have ht := wt_pos (h p (mem_filter.mp hp).1).1
    positivity
  rw [C, ← prod_filter_mul_prod_filter_not P (fun p ↦ p < 181) (fun t ↦ 1 + wt t / t)]
  exact (mul_le_mul (he.trans hx) hg h0 (by norm_num)).trans (by norm_num)

end
end Sieve373
namespace Sieve373
open Real Prime373 Finset
noncomputable section

theorem prod_order (P U : Finset ℕ) (f : ℕ → ℝ) (r : ℝ)
    (hr : 0 < r) (h0 : ∀ p ∈ P ∪ U, 0 ≤ f p)
    (h1 : ∀ p ∈ P, p ∉ U → f p ≤ r) (h2 : ∀ p ∈ U, p ∉ P → r ≤ f p) :
    (∏ p ∈ P, f p) * r^#U ≤ (∏ p ∈ U, f p) * r^#P := by
  have hb : ∀ p ∈ P ∪ U, 0 ≤ f p/r := fun p h ↦ div_nonneg (h0 p h) hr.le
  have he : ∏ p ∈ P, (f p / r) ≤ ∏ p ∈ U, (f p / r) := by
    refine le_trans (b := ∏ p ∈ P ∪ U, (f p / r)) ?_ ?_
    · refine prod_le_prod_of_subset_of_one_le subset_union_left
        (fun p h ↦ hb p (mem_union_left _ h)) ?_
      intro p h hp
      exact (one_le_div hr).mpr (h2 p ((mem_union.mp h).resolve_left hp) hp)
    · refine prod_le_prod_of_subset_of_le_one subset_union_right hb ?_
      intro p h hp
      exact (div_le_one hr).mpr (h1 p ((mem_union.mp h).resolve_right hp) hp)
  simp only [prod_div_distrib, prod_const] at he
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp he

theorem primorial_ge (P U : Finset ℕ) (r : ℕ)
    (hr : 0 < r) (h1 : ∀ p ∈ U, p ≤ r) (h2 : ∀ p ∈ P, p ∉ U → r ≤ p)
    (n : ℕ) (hn : #P = #U + n) : (den U:ℝ) * (r:ℝ)^n ≤ den P := by
  have h := prod_order U P (fun p ↦ p) r (by positivity) (fun p _ ↦ by positivity)
    (fun p h _ ↦ by exact_mod_cast h1 p h) (fun p h g ↦ by exact_mod_cast h2 p h g)
  rw [hn, pow_add, mul_comm ((r:ℝ)^#U), ← mul_assoc] at h
  rw [den, den, Nat.cast_prod, Nat.cast_prod]
  exact le_of_mul_le_mul_right h (by positivity)

def Factors (s n : ℕ) := n.primeFactors.filter fun p ↦ s < p

theorem factors_iff {s n p : ℕ} (hn : 0 < n) :
    p ∈ Factors s n ↔ p.Prime ∧ p ∣ n ∧ s < p := by
  rw [Factors, mem_filter, Nat.mem_primeFactors_of_ne_zero hn.ne', and_assoc]

theorem factors_den (s n : ℕ) (hn : 0 < n) : den (Factors s n) ≤ n := by
  apply Nat.le_of_dvd hn
  exact prod_primes_dvd _ (fun _ h ↦ ((factors_iff hn).mp h).1.prime)
    fun _ h ↦ ((factors_iff hn).mp h).2.1

theorem factors_good {q s n : ℕ} (hn : 0 < n)
    (h : ∀ p, Nat.Prime p → s < p → ¬p ∣ q) : GoodPrimes (Factors s n) q := by
  intro p hp
  obtain ⟨ht,_,hs⟩ := (factors_iff hn).mp hp
  exact ⟨ht,(ht.coprime_iff_not_dvd.mpr (h p ht hs)).symm⟩

end
end Sieve373
namespace Sieve373
open Real Prime373 Finset
noncomputable section

def cost (s n : ℕ) := R (Factors s n)

theorem basic {s n : ℕ} (hn : 0 < n) : 1 ≤ cost s n :=
  R_ge (factors_good (q := 1) hn fun _ hp _ ↦ hp.not_dvd_one)

theorem gp3 {q n : ℕ} (hn : 0 < n) (hq : q ∣ 6) : GoodPrimes (Factors 3 n) q := by
  apply factors_good hn
  intro p hp hh hd
  have he := hd.trans hq
  have hu := Nat.le_of_dvd (by decide : 0 < 6) he
  interval_cases p <;> first | omega | contradiction

theorem cost23 {n : ℕ} (hn : 0 < n) : cost 2 n ≤ 1.5 * cost 3 n := by
  have hs : Factors 2 n ⊆ insert 3 (Factors 3 n) := by
    intro p h
    obtain ⟨hp,hd,hl⟩ := (factors_iff hn).mp h
    rw [mem_insert, factors_iff hn]
    exact or_iff_not_imp_left.mpr fun he ↦ ⟨hp,hd,by omega⟩
  have hr (p : ℕ) (h : p ∈ insert 3 (Factors 3 n)) : 1 ≤ 1 + wt p := by
    apply le_add_of_nonneg_right
    apply (wt_pos _).le
    rcases mem_insert.mp h with rfl | hp
    · decide
    · exact ((factors_iff hn).mp hp).1
  have he : 3 ∉ Factors 3 n := by simp [Factors]
  have h : cost 2 n ≤ R (insert 3 (Factors 3 n)) :=
    prod_le_prod_of_subset_of_one_le hs
      (fun p h ↦ zero_le_one.trans (hr p (hs h))) (fun p h _ ↦ hr p h)
  rw [R, prod_insert he, show 1+wt 3=1.5 by norm_num [wt]] at h
  exact h

theorem mean3 {X q r : ℕ} {a : ℝ} {S : Finset ℕ}
    (hq : 0 < q) (hd : q ∣ 6) (ha : 0 ≤ a) (hab : a ≤ X)
    (hs : ∀ n ∈ S, a < n ∧ n ≤ X ∧ Nat.ModEq q n r) :
    ∑ n ∈ S, cost 3 n ≤ 1.116 * (((X:ℝ)-a)/q + 1 + log X) := by
  let P := (Nat.primesLE X).filter fun p ↦ 3 < p
  have hp (p : ℕ) (h : p ∈ P) : Nat.Prime p ∧ 3 < p :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hg : GoodPrimes P q := by
    intro p h
    obtain ⟨hp,hl⟩ := hp p h
    refine ⟨hp,(hp.coprime_iff_not_dvd.mpr (fun he ↦ ?_)).symm⟩
    have ht := he.trans hd
    have hu := Nat.le_of_dvd (by decide : 0 < 6) ht
    interval_cases p <;> first | omega | contradiction
  have hn (n : ℕ) (h : n ∈ S) : 0 < n := by
    exact_mod_cast ha.trans_lt (hs n h).1
  have hh : ∀ n ∈ S, 0 < n ∧ n ≤ X ∧ a ≤ n ∧ (n:ℝ) ≤ X ∧ Nat.ModEq q n r :=
    fun n h ↦ ⟨hn n h,(hs n h).2.1,(hs n h).1.le,Nat.cast_le.mpr (hs n h).2.1,(hs n h).2.2⟩
  have he (n : ℕ) (h : n ∈ S) : Factors 3 n = cut P n := by
    ext p
    rw [factors_iff (hn n h), cut, mem_filter]
    simp only [P, mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨hp,hd,he⟩ ↦ ⟨⟨⟨(Nat.le_of_dvd (hn n h) hd).trans (hs n h).2.1,hp⟩,he⟩,hd⟩,
      fun ⟨⟨⟨_,hp⟩,he⟩,hd⟩ ↦ ⟨hp,hd,he⟩⟩
  have hu := weighted hq hg hab hh
  rw [sum_congr rfl (fun n h ↦ congrArg R (he n h).symm)] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right (C_bound hp) ?_)
  have hl : 0 ≤ log X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · exact log_nonneg (by exact_mod_cast h)
  have : 0 ≤ (X:ℝ)-a := sub_nonneg.mpr hab
  positivity

end
end Sieve373
namespace Sieve373
open Real Finset
noncomputable section

def bill (S : Finset ℕ) (site : ℕ → ℕ) (price : ℕ → ℝ) (t : ℕ) :=
  ∑ i ∈ S, if site i = t then price i else 0

theorem bill_nonneg (S : Finset ℕ) (site : ℕ → ℕ) (price : ℕ → ℝ)
    (h : ∀ i ∈ S, 0 ≤ price i) (t : ℕ) : 0 ≤ bill S site price t := by
  exact sum_nonneg fun i hi ↦ by split_ifs <;> first | exact h i hi | exact le_rfl

theorem bill_ge {S : Finset ℕ} {site : ℕ → ℕ} {price : ℕ → ℝ}
    (h : ∀ i ∈ S, 0 ≤ price i) {t j : ℕ} (hj : j ∈ S) (he : site j = t) :
    price j ≤ bill S site price t := by
  unfold bill
  rw [← sum_filter]
  exact single_le_sum (fun i hi ↦ h i (mem_filter.mp hi).1) (mem_filter.mpr ⟨hj,he⟩)

theorem bill_sum (S T : Finset ℕ) (site : ℕ → ℕ) (price : ℕ → ℝ)
    (h : ∀ i ∈ S, 0 ≤ price i) : ∑ t ∈ T, bill S site price t ≤ ∑ i ∈ S, price i := by
  unfold bill
  rw [sum_comm]
  refine sum_le_sum fun i hi ↦ ?_
  by_cases e : site i ∈ T
  · simp [e]
  · simp [e,h i hi]

theorem strip_join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {q r : ℕ} {fee : ℕ → ℝ} (hfee : ∀ t, 0 ≤ fee t) :
    ∑ t ∈ strip a b q r, fee t + ∑ t ∈ strip b c q r, fee t ≤
      ∑ t ∈ strip a c q r, fee t := by
  have hd : Disjoint (strip a b q r) (strip b c q r) := by
    refine disjoint_left.mpr fun t h₁ h₂ ↦ ?_
    exact not_lt_of_ge (in_strip.mp h₁).2.1.le (in_strip.mp h₂).1
  rw [← sum_union hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ ↦ hfee t)
  intro t ht
  apply in_strip.mpr
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨h₁,h₂,h₃⟩ := in_strip.mp ht
    exact ⟨h₁,h₂.trans_le hbc,h₃⟩
  · obtain ⟨h₁,h₂,h₃⟩ := in_strip.mp ht
    exact ⟨hab.trans_lt h₁,h₂,h₃⟩

theorem band_cost {a U V : ℝ} {q r : ℕ} (hq : 0 < q)
    {P : Finset ℕ} (hp : GoodPrimes P q)
    {fee : ℕ → ℝ} (hfee : ∀ t, 0 ≤ fee t)
    (hu : R P ≤ U) (hv : (2:ℝ)^#P ≤ V) {b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ sift P (strip a b q r), R P ≤ fee t) :
    (b-a)/q ≤ ∑ t ∈ strip a b q r, fee t + U*V := by
  refine le_trans (sift_count (r:=r) ha hab hq hp) ?_
  rw [mul_add,mul_comm (R P), ← nsmul_eq_mul, ← sum_const]
  have hr := R_ge hp
  exact add_le_add ((sum_le_sum h).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦ hfee t))
    (mul_le_mul hu hv (by positivity) (by linarith))

set_option maxHeartbeats 1000000 in
theorem budget {S : Finset ℕ} {a U V ε : ℝ} {q r : ℕ} {P : ℕ → Finset ℕ}
    (f : ℕ → ℝ) {fee : ℕ → ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (_hε : 0 < ε) (hfee : ∀ t, 0 ≤ fee t)
    (hp : ∀ i ∈ S, GoodPrimes (P i) q)
    (he : ∀ i ∈ S, a ≤ f i ∧ R (P i) ≤ U ∧ (2:ℝ)^#(P i) ≤ V)
    (h : ∀ i ∈ S, ∀ t ∈ sift (P i) (strip a (f i) q r), R (P i) ≤ fee t ∨
      ∃ j ∈ S, f j = t ∧ R (P j) + ε ≤ fee t)
    (n : ℕ) (i : ℕ) (hi : i ∈ S) (hr : R (P i) ≤ 1 + (n+1:ℝ)*ε) :
    (f i - a)/q ≤ ∑ t ∈ strip a (f i) q r, fee t + (n+1:ℝ)*(U*V) := by
  have extend (m i : ℕ) (hi : i ∈ S) (hr : R (P i) ≤ 1 + (m+1:ℝ)*ε)
      (b : ℝ) (hab : a ≤ b) (hb : b ≤ f i)
      (hprev : (b-a)/q ≤ ∑ t ∈ strip a b q r, fee t + (m:ℝ)*(U*V))
      (hmax : ∀ j ∈ S, b < f j → f j < f i → 1 + (m:ℝ)*ε ≤ R (P j)) :
      (f i - a)/q ≤ ∑ t ∈ strip a (f i) q r, fee t + (m+1:ℝ)*(U*V) := by
    have hstep := band_cost (r:=r) hq (hp i hi) hfee (he i hi).2.1
      (he i hi).2.2 (ha.trans hab) hb
    have hg : ∀ t ∈ sift (P i) (strip b (f i) q r), R (P i) ≤ fee t := by
      intro t ht
      obtain ⟨hs,ht⟩ := mem_filter.mp ht
      obtain ⟨hl,hu,hm⟩ := in_strip.mp hs
      rcases h i hi t (mem_filter.mpr ⟨in_strip.mpr ⟨hab.trans_lt hl,hu,hm⟩,ht⟩) with h | ⟨j,hj,he,hh⟩
      · exact h
      · linarith [hmax j hj (by rw [he]; exact hl) (by rw [he]; exact hu)]
    have hw := strip_join (q:=q) (r:=r) hab hb hfee
    rw [show (f i-a)/q = (b-a)/q + (f i-b)/q by ring]
    linarith only [hprev, hstep hg, hw]
  have hbase (m : ℕ) (i : ℕ) (hi : i ∈ S) (hr : R (P i) ≤ 1 + (m+1:ℝ)*ε)
      (hmax : ∀ j ∈ S, a < f j → f j < f i → 1 + (m:ℝ)*ε ≤ R (P j)) :
      (f i - a)/q ≤ ∑ t ∈ strip a (f i) q r, fee t + (m+1:ℝ)*(U*V) := by
    have h₁ := R_ge (hp i hi)
    have h₂ : 0 ≤ U := by linarith [(he i hi).2.1]
    have h₃ : 0 ≤ V := le_trans (by positivity) (he i hi).2.2
    exact extend m i hi hr a le_rfl (he i hi).1 (by
      rw [sub_self,zero_div]
      exact add_nonneg (sum_nonneg fun t _ ↦ hfee t) (by positivity)) hmax
  induction n generalizing i with
  | zero =>
    apply hbase 0 i hi hr
    intro j hj _ _
    simpa using R_ge (hp j hj)
  | succ n ih =>
    let T := S.filter fun j ↦ f j < f i ∧ R (P j) ≤ 1 + ((n+1:ℕ):ℝ)*ε
    rcases T.eq_empty_or_nonempty with emp | ne
    · apply hbase (n+1) i hi hr
      intro j hj hl hu
      exact le_of_not_gt fun hg ↦ by
        have : j ∈ T := mem_filter.mpr ⟨hj,hu,hg.le⟩
        simp [emp] at this
    obtain ⟨j,hj,hmax⟩ := exists_max_image T f ne
    obtain ⟨hj,hlt,hcost⟩ := mem_filter.mp hj
    have hg := ih j hj (by simpa using hcost)
    refine extend (n+1) i hi hr (f j) ?_ hlt.le (by simpa using hg) ?_
    · exact (he j hj).1
    · intro k hk hl hu
      exact le_of_not_gt fun ht ↦ not_lt_of_ge (hmax k (mem_filter.mpr ⟨hk,hu,ht.le⟩)) hl

end
end Sieve373
namespace Sieve373

open Real Finset
noncomputable section

def paints (U L H : Finset ℕ) (b : Bool) :=
  ((U \ (L ∪ H)).powerset).image fun T ↦ T ∪ (if b then L else H)

theorem paints_sub {U L H : Finset ℕ} (hs : L ∪ H ⊆ U) (b : Bool) :
    paints U L H b ⊆ U.powerset := by
  intro t h
  obtain ⟨T,hT,rfl⟩ := mem_image.mp h
  apply mem_powerset.mpr
  exact union_subset ((mem_powerset.mp hT).trans sdiff_subset)
    ((show (if b then L else H) ⊆ L ∪ H by split <;> simp).trans hs)

theorem paints_size {U L H : Finset ℕ} (hs : L ∪ H ⊆ U) (b : Bool) :
    #(paints U L H b) * 2^#(L ∪ H) = #U.powerset := by
  have hf : (if b then L else H) ⊆ L ∪ H := by split <;> simp
  have he {T : Finset ℕ} (h : T ∈ (U \ (L ∪ H)).powerset) :
      (T ∪ (if b then L else H)) \ (L ∪ H) = T := by
    ext p
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨ht,hn⟩ ↦ ht.resolve_right (fun h ↦ hn (mem_union.mp (hf h))),
      fun ht ↦ ⟨Or.inl ht,fun hn ↦ (mem_sdiff.mp ((mem_powerset.mp h) ht)).2 (mem_union.mpr hn)⟩⟩
  rw [paints, card_image_of_injOn,card_powerset,card_powerset,← pow_add,
    card_sdiff_add_card_eq_card hs]
  intro T hT S hS h
  exact (he hT).symm.trans ((congrArg (fun X ↦ X \ (L ∪ H)) h).trans (he hS))

theorem paints_rule {U L H t : Finset ℕ} {b : Bool} (hd : Disjoint L H)
    (ht : t ∈ paints U L H b) {p : ℕ} :
    (p ∈ L → (p ∈ t ↔ b = true)) ∧ (p ∈ H → (p ∈ t ↔ b = false)) := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
  have hm : p ∈ L ∪ H → p ∉ T :=
    fun h hp ↦ (mem_sdiff.mp ((mem_powerset.mp hT) hp)).2 h
  constructor
  · intro hp
    have hn := hm (mem_union_left _ hp)
    have he : p ∉ H := disjoint_left.mp hd hp
    cases b <;> simp [hp,hn,he]
  · intro hp
    have hn := hm (mem_union_right _ hp)
    have he : p ∉ L := disjoint_left.mp hd.symm hp
    cases b <;> simp [hp,hn,he]

theorem color_count {S U : Finset ℕ} {L H : ℕ → Finset ℕ} (A : ℝ) (ha : 0 ≤ A)
    (hs : ∀ i ∈ S, L i ∪ H i ⊆ U) (hd : ∀ i ∈ S, Disjoint (L i) (H i))
    (he : ∀ i ∈ S, (2:ℝ)^#(L i ∪ H i) ≤ A)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → ¬Disjoint (L i) (L j))
    (hh : ∀ i ∈ S, ∀ j ∈ S, i < j → ¬Disjoint (H i) (L j)) :
    (#S:ℝ)*2 ≤ A := by
  let pairs := S ×ˢ (univ : Finset Bool)
  let F := fun p : ℕ × Bool ↦ paints U (L p.1) (H p.1) p.2
  have huniq {i j : ℕ} {b c : Bool} {T : Finset ℕ} (hi : i ∈ S) (hj : j ∈ S)
      (hij : i ≤ j) (ht : T ∈ paints U (L i) (H i) b) (hu : T ∈ paints U (L j) (H j) c) :
      (i,b) = (j,c) := by
    obtain ⟨p,hpi,hpj⟩ := not_disjoint_iff.mp (hl i hi j hj hij)
    have hb := (paints_rule (hd i hi) ht).1 hpi
    have hc := (paints_rule (hd j hj) hu).1 hpj
    have e : b = c := by
      have he := hb.symm.trans hc
      cases b <;> cases c <;> first | rfl | simp at he
    subst c
    rcases hij.eq_or_lt with h | h
    · rw [h]
    obtain ⟨p,hpi,hpj⟩ := not_disjoint_iff.mp (hh i hi j hj h)
    have he := ((paints_rule (hd i hi) ht).2 hpi).symm.trans ((paints_rule (hd j hj) hu).1 hpj)
    cases b <;> simp at he
  have dis : (pairs : Set (ℕ × Bool)).PairwiseDisjoint F := by
    rintro ⟨i,b⟩ hi ⟨j,c⟩ hj ne
    apply disjoint_left.mpr
    intro T ht hu
    have hi' := (mem_product.mp hi).1
    have hj' := (mem_product.mp hj).1
    rcases le_total i j with h|h
    · exact ne (huniq hi' hj' h ht hu)
    · exact ne (huniq hj' hi' h hu ht).symm
  have hu : pairs.biUnion F ⊆ U.powerset := by
    intro T ht
    obtain ⟨⟨i,b⟩,hi,h⟩ := mem_biUnion.mp ht
    exact paints_sub (hs i (mem_product.mp hi).1) b h
  have hsum : ∑ p ∈ pairs, (#(F p):ℝ) ≤ #U.powerset := by
    have h := card_le_card hu
    rw [card_biUnion dis] at h
    exact_mod_cast h
  have hx : (#pairs:ℝ) * #U.powerset ≤ A * #U.powerset := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum ha)
    rw [mul_sum]
    refine sum_le_sum fun ⟨i,b⟩ hi ↦ ?_
    have h := (mem_product.mp hi).1
    have hi' : (#(paints U (L i) (H i) b):ℝ) * 2^#(L i ∪ H i) = #U.powerset := by
      exact_mod_cast paints_size (hs i h) b
    rw [← hi',mul_comm A]
    exact mul_le_mul_of_nonneg_left (he i h) (by positivity)
  have hb : 0 < (#U.powerset:ℝ) := by rw [card_powerset]; positivity
  simpa [pairs] using le_of_mul_le_mul_right hx hb

end
end Sieve373

/-! ## Pointwise estimates and prime factor counts -/

namespace Sieve373
open Real Prime373 Finset
noncomputable section

theorem extreme {x : ℝ} (hx : 3200000 ≤ x) (P U : Finset ℕ)
    (h0 : ∀ p ∈ P ∪ U, Nat.Prime p) (h1 : ∀ p ∈ U, p ≤ 23)
    (h2 : ∀ p ∈ P, p ∉ U → 23 ≤ p) (h3 : (den P:ℝ) ≤ x) (A B : ℝ)
    (ha : 0 < A) (hb : 0 < B) (har : R U ≤ A) (hbr : 2^#U ≤ B)
    (has : (R U * (23/22))^20 * 3200000 ≤ A^20 * (den U:ℝ) * 23)
    (hbs : ((2:ℝ)^#U * 2)^4 * 3200000 ≤ B^4 * (den U:ℝ) * 23) :
    R P ≤ A * scale x ∧ (2:ℝ)^#P ≤ B * scale x ^ 5 := by
  have h0' (p : ℕ) (h : p ∈ P ∪ U) := wt_pos (h0 p h)
  have h : R P * (23/22)^#U ≤ R U * (23/22)^#P := by
    refine prod_order P U (fun p ↦ 1 + wt p) _ (by norm_num)
      (fun p h ↦ by linarith [h0' p h]) ?_ ?_
    · intro p hp hu
      have hge : (23:ℝ) ≤ p := by exact_mod_cast h2 p hp hu
      have hh : 0 < (p:ℝ) - 1 := by linarith
      unfold wt
      field_simp
      linarith
    · intro p hp _
      have hle : (p:ℝ) ≤ 23 := by exact_mod_cast h1 p hp
      have hgt : (1:ℝ) < p := by exact_mod_cast (h0 p (mem_union_right _ hp)).one_lt
      have hh : 0 < (p:ℝ) - 1 := by linarith
      unfold wt
      field_simp
      linarith
  have hs := scale_ge hx
  have hru : 1 ≤ R U := one_le_prod fun p h ↦ by linarith [h0' p (mem_union_right _ h)]
  have hrp : 1 ≤ R P := one_le_prod fun p h ↦ by linarith [h0' p (mem_union_left _ h)]
  rcases le_or_gt #P #U with hk | hk
  · have he : R P ≤ R U := by
      apply le_of_mul_le_mul_right _ (show 0 < (23/22 : ℝ)^#U by positivity)
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk)
        (zero_le_one.trans hru))
    exact ⟨(he.trans har).trans (le_mul_of_one_le_right ha.le hs),
      ((pow_le_pow_right₀ (by norm_num) hk).trans hbr).trans
         (le_mul_of_one_le_right hb.le (one_le_pow₀ hs))⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hk
  have hn' : #P = #U + (n+1) := by omega
  have hd := (primorial_ge P U 23 (by decide) h1 h2 (n+1) hn').trans h3
  norm_num only [Nat.cast_ofNat] at hd
  rw [pow_succ, mul_comm ((23:ℝ)^n), ← mul_assoc] at hd
  have hpu : R P ≤ R U * (23/22) * (23/22)^n := by
    rw [hn', pow_add, pow_succ] at h
    apply le_of_mul_le_mul_right _ (show 0 < (23/22 : ℝ)^#U by positivity)
    exact h.trans_eq (by ring)
  have he : 0 ≤ R P := zero_le_one.trans hrp
  have hz : 0 ≤ scale x := zero_le_one.trans hs
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
    have hy : (R U * (23/22))^20 * 3200000 * ((23/22:ℝ)^20)^n ≤ A^20 * x := by
      refine le_trans (mul_le_mul has (pow_le_pow_left₀ (by positivity) (by norm_num : (23/22:ℝ)^20 ≤ 23) n)
        (by positivity) (by positivity)) ?_
      linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ A^20 by positivity)]
    refine (pow_le_pow_left₀ he hpu 20).trans ?_
    rw [mul_pow, mul_pow A, ← pow_mul, mul_comm n, pow_mul]
    nlinarith only [hy, congrArg (fun t ↦ A^20*t) (scale_pow hx)]
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    have hy : ((2:ℝ)^#U * 2)^4 * 3200000 * ((2:ℝ)^4)^n ≤ B^4 * x := by
      refine le_trans (mul_le_mul hbs (pow_le_pow_left₀ (by positivity) (by norm_num : (2:ℝ)^4 ≤ 23) n)
        (by positivity) (by positivity)) ?_
      linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ B^4 by positivity)]
    rw [hn', pow_add, pow_succ (2:ℝ) n, mul_comm ((2:ℝ)^n), ← mul_assoc, mul_pow, mul_pow B,
      ← pow_mul, mul_comm n, pow_mul, ← pow_mul (scale x), show (5:ℕ)*4=20 by decide]
    nlinarith only [hy, congrArg (fun t ↦ B^4*t) (scale_pow hx)]

def s3 : Finset ℕ := {5,7,11,13,17,19}
def s0 : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37}
set_option maxHeartbeats 2000000 in
theorem extreme3 {x : ℝ} (hx : 3200000 ≤ x) {n : ℕ} (hn : 0 < n) (hne : (n:ℝ) ≤ x) :
    R (Factors 3 n) ≤ 1.95 * scale x ∧ (2:ℝ)^#(Factors 3 n) ≤ 70 * scale x ^ 5 := by
  refine extreme hx (Factors 3 n) s3 ?_ (by decide) ?_
    ((Nat.cast_le.mpr (factors_den 3 n hn)).trans hne) 1.95 70 (by norm_num) (by norm_num)
    (by norm_num [R,s3,wt]) (by norm_num [s3]) (by norm_num [den,R,wt,s3]) (by norm_num [den,s3])
  · intro p h
    exact (mem_union.mp h).elim (fun hp ↦ ((factors_iff hn).mp hp).1)
      ((by decide : ∀ p ∈ s3, Nat.Prime p) p)
  · intro p h he
    obtain ⟨hp,_,hs⟩ := (factors_iff hn).mp h
    exact le_of_not_gt fun hl ↦
      he ((by decide : ∀ p < 23, Nat.Prime p → 3 < p → p ∈ s3) p hl hp hs)

theorem extreme2 {x : ℝ} (hx : 3200000 ≤ x) {n : ℕ} (hn : 0 < n) (hne : (n:ℝ) ≤ x) :
    cost 2 n ≤ 2.925 * scale x ∧ (2:ℝ)^#(Factors 2 n) ≤ 140 * scale x ^ 5 := by
  obtain ⟨hr,hv⟩ := extreme3 hx hn hne
  have hs : Factors 2 n ⊆ insert 3 (Factors 3 n) := by
    intro p h
    obtain ⟨hp,hd,hl⟩ := (factors_iff hn).mp h
    rw [mem_insert, factors_iff hn]
    exact or_iff_not_imp_left.mpr fun he ↦ ⟨hp,hd,by omega⟩
  have ht : #(Factors 2 n) ≤ #(Factors 3 n)+1 := (card_le_card hs).trans (card_insert_le _ _)
  have hr' : cost 3 n ≤ 1.95 * scale x := hr
  exact ⟨by linarith [cost23 hn],(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht).trans
    (by rw [pow_succ]; linarith)⟩

theorem extremeV {x : ℝ} (hx : 3200000 ≤ x) {n : ℕ} (hn : 0 < n) (hne : (n:ℝ) ≤ 1.5*x) :
    (2:ℝ)^#(Factors 3 n) ≤ 140 * scale x ^ 5 := by
  have ha : 3200000 ≤ 1.5*x := by linarith
  have hm := scale_ge hx
  have hl := scale_ge ha
  apply (extreme3 ha hn hne).2.trans
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by have : 0 ≤ scale x := (by linarith); positivity)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (5:ℕ)*4=20 by decide]
  linarith [scale_pow hx,scale_pow ha]

theorem manycolors {x : ℝ} (hx : 3200000 ≤ x) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : (den P:ℝ) ≤ 1.83*x^2) : (2:ℝ)^#P ≤ 4096 * scale x ^ 10 := by
  have hs := scale_ge hx
  rcases le_or_gt #P 12 with hk | hk
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
      (by linarith [one_le_pow₀ hs (n:=10)])
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  have hl : ∀ p ∈ P, p ∉ s0 → 41 ≤ p := by
    intro p h he
    exact le_of_not_gt fun hl ↦ he
      ((by decide +kernel : ∀ p < 41, Nat.Prime p → p ∈ s0) p hl (hp p h))
  have he := (primorial_ge P s0 41 (by decide) (by decide) hl (n+1)
    (by rw [show #s0 = 12 by decide]; omega)).trans hd
  rw [show den s0 = 7420738134810 by decide +kernel] at he
  norm_num only [Nat.cast_ofNat] at he
  rw [pow_succ, ← scale_pow hx] at he
  have hz : 0 ≤ scale x := by linarith

  have hu : 16 * 41^n ≤ scale x ^ 40 := by
    nlinarith only [he, show 0 ≤ (41:ℝ)^n by positivity]
  have hg : 2 * (2:ℝ)^n ≤ scale x ^ 10 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, ← pow_mul (scale x)]
    exact le_trans (mul_le_mul (by norm_num : (2:ℝ)^4 ≤ 16)
      (pow_le_pow_left₀ (by positivity) (by norm_num : (2:ℝ)^4 ≤ 41) n)
      (by positivity) (by positivity)) hu
  rw [hn, pow_add]
  norm_num
  linarith

theorem primeerrors {x : ℕ} (hx : 3200000 ≤ (x:ℝ)) :
    (#x.primeFactors : ℝ) ≤ 52 * scale x ^ 10 := by
  have hx' : 0 < x := by exact_mod_cast (show (0:ℝ) < x by linarith)
  have h : (2:ℝ)^#x.primeFactors ≤ x := by
    rw [← Finset.prod_const]
    refine le_trans (Finset.prod_le_prod (fun _ _ ↦ by norm_num)
      (g := fun p : ℕ ↦ (p:ℝ)) (f := fun _ ↦ (2:ℝ)) (fun p h ↦ ?_)) ?_
    · exact_mod_cast (Nat.mem_primeFactors.mp h).1.two_le
    · rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hx' (Nat.prod_primeFactors_dvd x)
  have hu := log_le_log (by positivity) h
  rw [log_pow] at hu
  have hs := scale_ge hx
  have hm := pow_le_pow_right₀ hs (by decide : 6 ≤ 10)
  nlinarith [log_hi hx, log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) #x.primeFactors,
    one_le_pow₀ hs (n:=10)]

theorem odd_spread {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (h : P.Nonempty) : 2 * #P + 1 ≤ P.max' h := by
  let f := fun p : ℕ ↦ p/2
  have ho (p : ℕ) (hx : p ∈ P) : p = 2 * f p + 1 := by
    obtain ⟨hp',h2⟩ := hp p hx
    obtain ⟨u, hu⟩ := hp'.odd_of_ne_two h2.ne'
    dsimp [f]
    omega
  have hs : #P ≤ #(Icc 1 (f (P.max' h))) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hx
      have := (hp p hx).2
      apply mem_Icc.mpr
      have hh := le_max' P p hx
      unfold f
      omega
    · intro p h₁ r h₂ he
      rw [ho p h₁, ho r h₂, he]
  rw [Nat.card_Icc] at hs
  have he := ho _ (P.max'_mem h)
  omega

theorem cost_cap {P U : Finset ℕ} {r : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 3 < p)
    (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ r)
    (hr : 1 < r) (hsmall : ∀ p < r, Nat.Prime p → 3 < p → p ∈ U)
    (hc : #P ≤ #U) : R P ≤ R U := by
  have hpr (p) (h : p ∈ P ∪ U) : Nat.Prime p :=
    (mem_union.mp h).elim (fun hm ↦ (hp p hm).1) (fun hm ↦ (hu p hm).1)
  have hrp : 1 < (r:ℝ) := by exact_mod_cast hr
  have hrw : 1 ≤ 1 + wt r := le_add_of_nonneg_right (by unfold wt; have : 0 < (r:ℝ)-1 := (by linarith); positivity)
  have h : R P * (1+wt r)^#U ≤ R U * (1+wt r)^#P := by
    refine prod_order P U (fun p ↦ 1 + wt p) _ (by linarith)
      (fun p h ↦ by linarith [wt_pos (hpr p h)]) ?_ ?_
    · intro p h he
      have hge : (r:ℝ) ≤ p := by
        exact_mod_cast le_of_not_gt fun hl ↦ he (hsmall p hl (hp p h).1 (hp p h).2)
      unfold wt
      have : 0 < (r:ℝ)-1 := by linarith
      gcongr
    · intro p h _
      have hle : (p:ℝ) ≤ r := by exact_mod_cast (hu p h).2
      have hgt : (1:ℝ) < p := by exact_mod_cast (hu p h).1.one_lt
      have : 0 < (p:ℝ)-1 := by linarith
      unfold wt
      gcongr
  have hru : 1 ≤ R U := one_le_prod fun p h ↦ by linarith [wt_pos (hu p h).1]
  exact le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hrw hc)
    (zero_le_one.trans hru))) (pow_pos (zero_lt_one.trans_le hrw) _)

theorem card_cap {P U : Finset ℕ} {r : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 3 < p)
    (hu : ∀ p ∈ U, p ≤ r)
    (hr : 1 < r) (hsmall : ∀ p < r, Nat.Prime p → 3 < p → p ∈ U)
    (hd : (den P:ℝ) < den U * (r:ℝ)) : #P ≤ #U := by
  by_contra! h
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  have hm := primorial_ge P U r (by omega) hu
    (fun p h he ↦ le_of_not_gt fun hl ↦ he (hsmall p hl (hp p h).1 (hp p h).2))
    (n+1) (by omega)
  have hrp : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left
    (le_self_pow₀ hrp (by omega : n+1 ≠ 0)) (Nat.cast_nonneg _)).trans hm) hd

theorem cap6 {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ 3 < p) (h : #P ≤ 6) :
    R P ≤ 1.95 := by
  exact (cost_cap (U:=s3) hp (by decide) (by decide : 1 < 23) (by decide)
    (by rwa [show #s3=6 by decide])).trans (by norm_num [R,s3,wt])

def s8 : Finset ℕ := {5,7,11,13,17,19,23,29}

theorem capT {n : ℕ} (hn : 0 < n) :
    ((n:ℝ) < 36000000 → cost 3 n ≤ 1.95) ∧
    ((n:ℝ) < 30000000000 → cost 3 n ≤ 2.12) := by
  have hp : ∀ p ∈ Factors 3 n, p.Prime ∧ 3 < p :=
    fun p h ↦ ⟨((factors_iff hn).mp h).1,((factors_iff hn).mp h).2.2⟩
  have hd : (den (Factors 3 n):ℝ) ≤ n := Nat.cast_le.mpr (factors_den 3 n hn)
  constructor
  · intro h
    apply cap6 hp
    exact (card_cap (U:=s3) hp (by decide) (by decide : 1 < 23) (by decide)
      (by rw [show den s3 = 1616615 by decide]; norm_num only [Nat.cast_ofNat]; linarith)).trans (by decide)
  · intro h
    refine (cost_cap (U:=s8) hp (by decide) (by decide : 1 < 31) (by decide)
      (card_cap hp (by decide) (by decide : 1 < 31) (by decide) ?_)).trans ?_
    · rw [show den s8 = 1078282205 by decide]; norm_num only [Nat.cast_ofNat]; linarith
    · norm_num [s8,R,wt]

end
end Sieve373

namespace Sieve373
open Real Prime373 Finset
noncomputable section

theorem shifted {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ 3 < p)
    (h : P.Nonempty) : 2 * #P + 3 ≤ P.max' h := by
  let Q := insert 3 P
  have hn : 3 ∉ P := fun hm ↦ lt_irrefl _ (hp 3 hm).2
  have hq : Q.Nonempty := insert_nonempty _ _
  have hc : #Q = #P+1 := card_insert_of_notMem hn
  have hm := odd_spread (P:=Q) (by
    intro p hm
    rcases mem_insert.mp hm with he|he
    · exact he.symm ▸ (by decide : Nat.Prime 3 ∧ 2 < 3)
    · exact ⟨(hp p he).1,lt_trans (by decide : 2 < 3) (hp p he).2⟩) hq
  have hu : Q.max' hq ≤ P.max' h := by
    rcases mem_insert.mp (max'_mem Q hq) with he|he
    · exact he.trans_le (hp _ (max'_mem P h)).2.le
    · exact le_max' P _ he
  omega

set_option maxHeartbeats 800000 in
theorem R_square (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ 3 < p) (h6 : 6 ≤ #P) :
    (R P)^2 ≤ 0.5*(#P:ℝ)+0.82 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
  rcases h6.eq_or_lt with he | he
  · have hpos : 0 ≤ R P :=
      prod_nonneg fun p h ↦ by linarith [wt_pos (hp p h).1]
    rw [← he]
    exact (pow_le_pow_left₀ hpos (cap6 hp he.ge) _).trans (by norm_num)
  have h : P.Nonempty := card_pos.mp (by omega)
  let p := P.max' h
  have hm : p ∈ P := max'_mem P h
  have hcard := card_erase_add_one hm
  have hi := ih (P.erase p) (erase_ssubset hm) (fun i h ↦ hp i (mem_of_mem_erase h)) (by omega)
  have hc : (#(P.erase p):ℝ)+1 = #P := by exact_mod_cast hcard
  have hh : 2*(#P:ℝ)+3 ≤ p := by exact_mod_cast shifted hp h
  have hk : (6:ℝ) < #P := by exact_mod_cast he
  have hgt : 0 < (p:ℝ)-1 := by linarith
  have hr : R P = p / ((p:ℝ)-1) * R (P.erase p) := by
    rw [← wt_val (hp p hm).1, R, R, mul_prod_erase P (fun u ↦ 1 + wt u) hm]
  rw [hr,mul_pow]
  calc
    _ ≤ ((2*(#P:ℝ)+3)/(2*(#P:ℝ)+2))^2 * (0.5*(#P:ℝ)+0.32) := by
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (by linarith) (sq_nonneg _) (sq_nonneg _)
      exact (div_le_div_iff₀ hgt (by positivity)).mpr (by nlinarith)
    _ ≤ _ := by
      field_simp
      nlinarith

theorem R_log {x : ℝ} (hx : 3200000 ≤ x) {n : ℕ} (hn : 0 < n) (hne : (n:ℝ) ≤ x) :
    cost 2 n ≤ 0.7575 * √(log x) := by
  let P := Factors 3 n
  have hp : ∀ p ∈ P, Nat.Prime p ∧ 3 < p :=
    fun p h ↦ ⟨((factors_iff hn).mp h).1,((factors_iff hn).mp h).2.2⟩
  have hl := log_lo hx
  have hr : R P ≤ 0.505 * √(log x) := by
    have hs := sq_sqrt (by linarith : 0 ≤ log x)
    rcases le_or_gt #P 6 with hk|hk
    · refine (cap6 hp hk).trans ?_
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (by nlinarith)
    have hsq := R_square P hp hk.le
    obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le (show 6 ≤ #P by omega)
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hu : ∀ p ∈ P, p ∉ s3 → 23 ≤ p := by
      intro p hm he
      exact le_of_not_gt fun h ↦ he
        ((by decide : ∀ p < 23, Nat.Prime p → 3 < p → p ∈ s3) p h (hp p hm).1 (hp p hm).2)
    have h1 := primorial_ge P s3 23 (by decide) (by decide) hu k
      (by rw [show #s3 = 6 by decide]; exact hk')
    have h2 : (den P:ℝ) ≤ x := (Nat.cast_le.mpr (factors_den 3 n hn)).trans hne
    have h3 := h1.trans h2
    rw [show den s3 = 1616615 by decide] at h3
    norm_num only [Nat.cast_ofNat] at h3
    have h4 := log_le_log (by positivity) h3
    rw [log_mul (by norm_num) (by positivity), log_pow] at h4
    have h5 := log_le_log (by norm_num : (0:ℝ) < 2^19*3) (by norm_num : (2:ℝ)^19*3 ≤ 1616615)
    have h6 := log_le_log (by norm_num : (0:ℝ) < 3*7) (by norm_num : (3:ℝ)*7 ≤ 23)
    rw [log_mul (by norm_num) (by norm_num), log_pow] at h5
    rw [log_mul (by norm_num) (by norm_num)] at h6
    have h7 : 3 ≤ log 23 := by linarith [log_three_gt_d9,log7.1]
    rw [hk'] at hsq
    push_cast at hsq h5
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    nlinarith only [h4,h5,hsq,hs,hk1,log_two_gt_d9,log_three_gt_d9,
      mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k)]
  change cost 3 n ≤ _ at hr
  linarith [cost23 hn]

end
end Sieve373

/-! ## Exceptional runs and charging on a progression -/

namespace Greedy373
open Finset Prime373 Sieve373
noncomputable section

structure Prefix (x k : ℕ) : Prop where
  large : 500000 ≤ x
  big : 3200000 ≤ x
  comp : Cmp x
  absent : ∀ i, 0 < i → i < k → a i ≠ x
  ih : ∀ i, 0 < i → i < k → Cmp (a i) → a i < x → Good (a i) (a (i+1))

def rare (x k : ℕ) :=
  (Ico 1 k).filter fun i ↦ a i ≤ x ∧ x < a (i+1) ∧ i+1 < k ∧
    ((a i).Prime ∨ (i+2 < k ∧ x < a (i+2)))

def leader (x n : ℕ) := Nat.findGreatest (fun i ↦ a i ≤ x) n

theorem lead {x n : ℕ} (hx : 500000 ≤ x) (hn : 0 < n) (hh : x < a n) :
    0 < leader x n ∧ leader x n < n ∧ a (leader x n) ≤ x ∧
    ∀ j, leader x n < j → j ≤ n → x < a j := by
  have h1 : a 1 ≤ x := by rw [seed (by decide : 1 ≤ 3)]; omega
  have he : a (leader x n) ≤ x := Nat.findGreatest_spec (P := fun i ↦ a i ≤ x)
    (show 1 ≤ n by omega) h1
  have hl : 1 ≤ leader x n := Nat.le_findGreatest (P := fun i ↦ a i ≤ x) hn h1
  have hu : leader x n ≤ n := Nat.findGreatest_le _
  have hne : leader x n ≠ n := fun e ↦ by rw [e] at he; omega
  exact ⟨hl,by omega,he,fun j hj hjn ↦ lt_of_not_ge (Nat.findGreatest_is_greatest
    (P := fun i ↦ a i ≤ x) hj hjn)⟩

theorem exceptional_run {x n k : ℕ} (hx : 500000 ≤ x) (hn : 0 < n) (hh : x < a n)
    (hnk : n < k) (h : x < a (n-1) ∨ (a (n-1)).Prime) : leader x n ∈ rare x k := by
  obtain ⟨hl,hu,he,hs⟩ := lead hx hn hh
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,he,hs _ (by omega) (by omega),by omega,?_⟩
  by_cases hc : leader x n + 2 ≤ n
  · exact Or.inr ⟨by omega,hs _ (by omega) hc⟩
  rw [show n-1=leader x n by omega] at h
  exact Or.inl (h.resolve_left (not_lt.mpr he))

theorem rare_prime {x k : ℕ} (p : Prefix x k) :
    #((rare x k).filter fun i ↦ (a i).Prime) ≤ #x.primeFactors := by
  refine card_le_card_of_injOn a ?_ injective.injOn
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  obtain ⟨_,_,hh,hk,_⟩ := mem_filter.mp hi
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,(Nat.zero_lt_of_lt p.comp.1).ne'⟩
  by_contra hn
  have hc : x.Coprime (a (i+1-1)) := by simpa using (hp.coprime_iff_not_dvd.mpr hn).symm
  obtain ⟨j,hj,hji,he⟩ := passed p.large (Nat.succ_pos i) hh p.comp (by omega) hh hc
  exact p.absent j hj (by omega) he

theorem rare_comp {x k : ℕ} (p : Prefix x k) :
    (#((rare x k).filter fun i ↦ ¬(a i).Prime):ℝ) * 2 ≤ 4096 * scale x ^ 10 := by
  let S := (rare x k).filter fun i ↦ ¬(a i).Prime
  let L := fun i ↦ (a i).primeFactors
  let H := fun i ↦ (a (i+1)).primeFactors
  let U := Nat.primesLE (4*x^2)
  have hs (i) (h : i ∈ S) : 0 < i ∧ Cmp (a i) ∧ a i < x ∧ x < a (i+1) ∧ x < a (i+2) ∧
      a (i+1) < 4*a i := by
    obtain ⟨hi,hn⟩ := mem_filter.mp h
    obtain ⟨ht,hl,hu,hk,he⟩ := mem_filter.mp hi
    have hg := (mem_Ico.mp ht).1
    have ht' := high_index p.large (Nat.succ_pos i) hu
    have hc : Cmp (a i) := ⟨bigger (by omega),hn⟩
    have ha := lt_of_le_of_ne hl (p.absent i hg (by omega))
    exact ⟨hg,hc,ha,hu,(he.resolve_left hn).2,(p.ih i hg (by omega) hc ha).1⟩
  have hl (i) (h : i ∈ S) : L i ∪ H i = (a i * a (i+1)).primeFactors :=
    (Nat.primeFactors_mul (pos (hs i h).1).ne' (pos (Nat.succ_pos i)).ne').symm
  have hu (i) (h : i ∈ S) : a i * a (i+1) ≤ 4*x^2 := by
    obtain ⟨_,_,hh,_,_,he⟩ := hs i h
    nlinarith
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.big
  apply color_count (S:=S) (L:=L) (H:=H) (U:=U) _ (by positivity)
  · intro i hi
    rw [hl i hi]
    intro t ht
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp ht
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans (hu i hi),hpr⟩
  · intro i hi
    exact (adjacent (hs i hi).1).symm.disjoint_primeFactors
  · intro i hi
    rw [hl i hi]
    have hne := Nat.mul_pos (pos (hs i hi).1) (pos (Nat.succ_pos i))
    apply manycolors hx (fun r hr ↦ (Nat.mem_primeFactors.mp hr).1)
    obtain ⟨hi0,hc,ha,hh,_⟩ := hs i hi
    have hlt : i < k := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
    have hsmall := (p.ih i hi0 hlt hc ha).2.2.2.resolve_right (by have := p.big; omega)
    have hden : (den (a i * a (i+1)).primeFactors:ℝ) ≤ (a i:ℝ)*a (i+1) := by
      exact_mod_cast Nat.le_of_dvd hne (Nat.prod_primeFactors_dvd _)
    have h1 : (a i:ℝ) < x := Nat.cast_lt.mpr ha
    have h2 : (100:ℝ)*a (i+1) < 183*a i := by exact_mod_cast hsmall
    nlinarith [mul_lt_mul_of_pos_left h2 (show 0 < (a i:ℝ) by exact_mod_cast pos hi0)]
  · intro i hi j hj hij
    obtain ⟨hi',ci,_,h₁,_,_⟩ := hs i hi
    obtain ⟨hj',cj,hxj,_⟩ := hs j hj
    rw [show L i = (a i).primeFactors by rfl, show L j = (a j).primeFactors by rfl,
      Nat.disjoint_primeFactors (pos hi').ne' (pos hj').ne']
    rcases hij.eq_or_lt with h | h
    · subst j
      simpa [Nat.Coprime] using ci.1.ne'
    · simpa using must_meet p.large (Nat.succ_pos i) h₁ cj hxj.le h
  · intro i hi j hj hij
    obtain ⟨hi',_,_,h₁,h₂,_⟩ := hs i hi
    obtain ⟨hj',cj,hxj,_⟩ := hs j hj
    have hm : i+2 ≤ j := by
      have hn : j ≠ i+1 := fun e ↦ by rw [e] at hxj; omega
      omega
    rw [show H i = (a (i+1)).primeFactors by rfl, show L j = (a j).primeFactors by rfl,
      Nat.disjoint_primeFactors (pos (Nat.succ_pos i)).ne' (pos hj').ne']
    simpa using must_meet p.large (by omega : 0 < i+2) h₂ cj hxj.le hm

theorem rare_card {x k : ℕ} (p : Prefix x k) : (#(rare x k):ℝ) ≤ exceptional x := by
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.big
  have he := (Nat.cast_le (α:=ℝ)).mpr (rare_prime p)
  unfold exceptional
  rw [← card_filter_add_card_filter_not (s:=rare x k) (fun i ↦ (a i).Prime), Nat.cast_add]
  linarith [rare_comp p, primeerrors hx]

def exits (x k : ℕ) :=
  (Ico 1 k).filter fun n ↦ x < a n ∧ a (n+1) ≤ x ∧ (x < a (n-1) ∨ (a (n-1)).Prime)

theorem exits_card {x k : ℕ} (p : Prefix x k) : (#(exits x k):ℝ) ≤ exceptional x := by
  have h : #(exits x k) ≤ #(rare x k) := by
    refine card_le_card_of_injOn (leader x) ?_ ?_
    · intro n hn
      obtain ⟨hn,hh,_,he⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      exact exceptional_run p.large hl hh hu he
    · have hm {i j} (hi : i ∈ exits x k) (hj : j ∈ exits x k)
          (he : leader x i = leader x j) (hlt : i < j) : False := by
        obtain ⟨hi,hh,h₁,_⟩ := mem_filter.mp hi
        obtain ⟨hj,h₂,_⟩ := mem_filter.mp hj
        have hl := (lead p.large (mem_Ico.mp hi).1 hh).2.1
        have hu := (lead p.large (mem_Ico.mp hj).1 h₂).2.2.2 (i+1) (by omega) hlt
        omega
      intro i hi j hj he
      exact le_antisymm (le_of_not_gt (hm hj hi he.symm)) (le_of_not_gt (hm hi hj he))
  exact (Nat.cast_le.mpr h).trans (rare_card p)

end
end Greedy373

namespace Greedy373
open Finset Prime373 Sieve373
noncomputable section
open Classical

def lefts (x k : ℕ) (l u : ℝ) (q r : ℕ) :=
  (Ico 1 k).filter fun i ↦ Cmp (a i) ∧ a i < x ∧ a (i+1) ∈ strip l u q r

theorem lefts_spec {x k i : ℕ} {l u : ℝ} {q r : ℕ} (p : Prefix x k)
    (hi : i ∈ lefts x k l u q r) :
    0 < i ∧ i < k ∧ Cmp (a i) ∧ a i < x ∧ a (i+1) ∈ strip l u q r ∧ Good (a i) (a (i+1)) := by
  obtain ⟨hi,hc,hx,ht⟩ := mem_filter.mp hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  exact ⟨hl,hu,hc,hx,ht,p.ih i hl hu hc hx⟩

theorem capture_cost {x k i t : ℕ} {l u : ℝ} {q r : ℕ} (p : Prefix x k)
    (hl : (x:ℝ) ≤ l) (hu : u ≤ 4*x) (_hi : 0 < i) (hik : i ≤ k)
    (hc : Cmp (a i)) (hx : a i ≤ x) (ht : t ∈ strip l u q r)
    (hsm : t < a (i+1)) (hco : Nat.Coprime t (a i)) (hpr : ¬ Nat.Prime t) :
    (∃ n ∈ exits x k, a n = t) ∨ (∃ j ∈ lefts x k l u q r, a (j+1) = t) := by
  have ht' := in_strip.mp ht
  have htx : x < t := by exact_mod_cast hl.trans_lt ht'.1
  have ht4 : t ≤ 4*x := by exact_mod_cast (ht'.2.1.le.trans hu)
  have hm : Cmp t := ⟨p.comp.1.trans htx,hpr⟩
  obtain ⟨n,hn,hni,he⟩ := passed p.large (Nat.succ_pos i) (htx.trans hsm) hm ht4 hsm
    (by simpa using hco)
  have hn' : n < i := by
    have hne : n ≠ i := fun e ↦ by rw [e] at he; omega
    omega
  have hh : x < a n := he.symm ▸ htx
  have hg := high_index p.large hn hh
  have hd : a (n+1) ≤ x := by
    by_contra! h
    have := must_meet p.large (Nat.succ_pos n) h hc hx hn'
    exact this (by simpa [he] using hco)
  by_cases hb : x < a (n-1) ∨ (a (n-1)).Prime
  · exact Or.inl ⟨n,mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,by omega⟩,hh,hd,hb⟩,he⟩
  push Not at hb
  have hm' : a (n-1) < x := lt_of_le_of_ne hb.1 (p.absent (n-1) (by omega) (by omega))
  have he' : a (n-1+1) = t := by rwa [Nat.sub_add_cancel hn]
  refine Or.inr ⟨n-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
    ⟨bigger (by omega),hb.2⟩,hm',he'.symm ▸ ht⟩,he'⟩

def rounds (U ε : ℝ) : ℕ := ⌊(U-1)/ε⌋₊

theorem rounds_lo {U ε : ℝ} (hε : 0 < ε) : U ≤ 1 + (rounds U ε + 1:ℝ)*ε := by
  have h : (U-1)/ε < (rounds U ε:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ hε).mp h]

theorem rounds_hi {U ε : ℝ} (hu : 1 ≤ U) (hε : 0 < ε) :
    (rounds U ε + 1:ℝ) ≤ (U-1)/ε + 1 :=
  add_le_add (Nat.floor_le (div_nonneg (sub_nonneg.mpr hu) hε.le)) le_rfl

theorem sift_coprime {n t s : ℕ} (hn : 0 < n) (ht : ∀ p ∈ Factors s n, ¬p ∣ t)
    (hl : ∀ p, Nat.Prime p → p ≤ s → p ∣ t → ¬p ∣ n) : Nat.Coprime t n := by
  by_contra he
  obtain ⟨r,hr,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  rcases le_or_gt r s with h|h
  · exact hl r hr h h₁ h₂
  · exact ht r ((factors_iff hn).mpr ⟨hr,h₂,h⟩) h₁

set_option maxHeartbeats 1600000 in
theorem transfer {x k q r s : ℕ} {l u U V ε M : ℝ} {W : Finset ℕ}
    (p : Prefix x k) (hk : 0 < k) (he : a k = x)
    (hl : (x:ℝ) ≤ l) (hlu : l < u) (hu : u ≤ 4*x) (htop : u ≤ a (k+1))
    (hq : 0 < q) (hε : 0 < ε) (hM : 0 ≤ M)
    (hp : ∀ n, 0 < n → n ≤ x → GoodPrimes (Factors s n) q)
    (hv : ∀ n, 0 < n → n ≤ x → cost s n ≤ U ∧ (2:ℝ)^#(Factors s n) ≤ V)
    (hc : ∀ i ∈ insert k (lefts x k l u q r), ∀ t ∈ strip l u q r,
      ∀ d, Nat.Prime d → d ≤ s → d ∣ t → ¬ d ∣ a i)
    (hw : ∀ i ∈ insert k (lefts x k l u q r), ∀ t ∈ strip l u q r,
      Nat.Prime t → t ∈ W ∧ cost s (a i) ≤ M) :
    (u-l)/q ≤ (∑ i ∈ lefts x k l u q r, (cost s (a i) + ε)) +
      U*(exceptional x + (rounds U ε + 1:ℝ)*V) + #W*M := by
  let B := lefts x k l u q r
  let S := insert k B
  let f (i : ℕ) := if i = k then u else (a (i+1):ℝ)
  let price (i : ℕ) := cost s (a i) + ε
  let fee (t : ℕ) := bill B (fun i ↦ a (i+1)) price t +
      bill (exits x k) a (fun _ ↦ U) t + bill W id (fun _ ↦ M) t
  have hp0 : 0 ≤ U := by
    have ht := pos hk
    linarith [basic (s:=s) ht, (hv _ ht he.le).1]
  have hB (i) (hi : i ∈ B) : 0 < i ∧ i < k ∧ Cmp (a i) ∧ a i < x ∧
      a (i+1) ∈ strip l u q r ∧ Good (a i) (a (i+1)) := lefts_spec p hi
  have hS (i) (hi : i ∈ S) :
      0 < i ∧ i ≤ k ∧ Cmp (a i) ∧ a i ≤ x ∧ l ≤ f i ∧ f i ≤ u ∧ f i ≤ a (i+1) := by
    rcases mem_insert.mp hi with h|h
    · subst i
      exact ⟨hk,le_rfl,he.symm ▸ p.comp,he.le,by simp [f,hlu.le],by simp [f],
        by simpa [f] using htop⟩
    · obtain ⟨hi,hik,hc,hx,ht,_⟩ := hB _ h
      obtain ⟨h₁,h₂,_⟩ := in_strip.mp ht
      simp only [f, if_neg hik.ne]
      exact ⟨hi,hik.le,hc,hx.le,h₁.le,h₂.le,le_rfl⟩
  have hpB (i) (hi : i ∈ B) : 0 ≤ price i :=
    add_nonneg (zero_le_one.trans (basic (pos (hB i hi).1))) hε.le
  have hn (t) := bill_nonneg B (fun i ↦ a (i+1)) price hpB t
  have hd (t) := bill_nonneg (exits x k) a (fun _ ↦ U) (fun _ _ ↦ hp0) t
  have hm (t) := bill_nonneg W id (fun _ ↦ M) (fun _ _ ↦ hM) t
  have hfee (t : ℕ) : 0 ≤ fee t := add_nonneg (add_nonneg (hn t) (hd t)) (hm t)
  have hg (i) (hi : i ∈ S) : GoodPrimes (Factors s (a i)) q :=
    hp _ (pos (hS i hi).1) (hS i hi).2.2.2.1
  have hh (i) (hi : i ∈ S) :
      l ≤ f i ∧ R (Factors s (a i)) ≤ U ∧ (2:ℝ)^#(Factors s (a i)) ≤ V :=
    ⟨(hS i hi).2.2.2.2.1, hv _ (pos (hS i hi).1) (hS i hi).2.2.2.1⟩
  have hpay (i) (hi : i ∈ S) (t) (ht : t ∈ sift (Factors s (a i)) (strip l (f i) q r)) :
      R (Factors s (a i)) ≤ fee t ∨ ∃ j ∈ S, f j = t ∧ R (Factors s (a j)) + ε ≤ fee t := by
    obtain ⟨hi0,hik,hcomp,hix,_,hule,hnext⟩ := hS i hi
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    obtain ⟨hlt,htu,hmod⟩ := in_strip.mp ht
    have htest : t ∈ strip l u q r := in_strip.mpr ⟨hlt,htu.trans_le hule,hmod⟩
    have hco := sift_coprime (pos hi0) ht' (hc i hi t htest)
    have h₁ := hn t
    have h₂ := hd t
    have h₃ := hm t
    by_cases htpr : Nat.Prime t
    · obtain ⟨hmem,hmax⟩ := hw i hi t htest htpr
      have h₄ := bill_ge (site:=id) (price:=fun _ ↦ M) (fun _ _ ↦ hM) hmem (t:=t) rfl
      left
      exact (show R (Factors s (a i)) ≤ M from hmax).trans
        (h₄.trans (le_add_of_nonneg_left (add_nonneg h₁ h₂)))
    have hsm : t < a (i+1) := by exact_mod_cast htu.trans_le hnext
    rcases capture_cost p hl hu hi0 hik hcomp hix htest hsm hco htpr with
      ⟨n,hmem,he⟩ | ⟨j,hmem,he⟩
    · have h₄ := bill_ge (site:=a) (price:=fun _ ↦ U) (fun _ _ ↦ hp0) hmem he
      left
      exact (hh i hi).2.1.trans (h₄.trans ((le_add_of_nonneg_left h₁).trans
        (le_add_of_nonneg_right h₃)))
    · have h₄ := bill_ge (site:=fun i ↦ a (i+1)) hpB hmem he
      have hne := (hB j hmem).2.1.ne
      exact Or.inr ⟨j,mem_insert_of_mem hmem,by simp [f,hne,he],
        h₄.trans ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))⟩
  have hsum := budget (S:=S) (P:=fun i ↦ Factors s (a i)) (r:=r) f hq
    ((Nat.cast_nonneg x).trans hl) hε hfee hg hh hpay (rounds U ε) k
    (mem_insert_self _ _) ((hh k (mem_insert_self _ _)).2.1.trans (rounds_lo hε))
  rw [show f k = u by simp [f]] at hsum
  let T := strip l u q r
  have h₁ := bill_sum B T (fun i ↦ a (i+1)) price hpB
  have h₂ := bill_sum (exits x k) T a (fun _ ↦ U) (fun _ _ ↦ hp0)
  have h₃ := bill_sum W T id (fun _ ↦ M) (fun _ _ ↦ hM)
  rw [sum_const,nsmul_eq_mul] at h₂ h₃
  refine hsum.trans ?_
  unfold fee
  rw [sum_add_distrib,sum_add_distrib]
  change _ ≤ (∑ i ∈ B, price i) + U*(exceptional x + (rounds U ε + 1:ℝ)*V) + #W*M
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right (exits_card p) hp0]

end
end Greedy373

namespace Greedy373
open Finset Prime373 Sieve373
noncomputable section
theorem gp2 {n : ℕ} (hn : 0 < n) : GoodPrimes (Factors 2 n) 2 := by
  apply factors_good hn
  intro p hp h hd
  exact not_le.mpr h (Nat.le_of_dvd (by decide : 0 < 2) hd)

theorem odd_gap {x k : ℕ} {l u : ℝ} {q r : ℕ} (p : Prefix x k) (hl : (x:ℝ) ≤ l)
    (ho : ∀ i ∈ lefts x k l u q r, ¬ 2 ∣ a i)
    (n : ℕ) (hn : n ∈ (lefts x k l u q r).image a)
    (m : ℕ) (hm : m ∈ (lefts x k l u q r).image a) (hnm : n < m) : n + 6 ≤ m := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have meet (v) (hv : v ∈ lefts x k l u q r) (w) (hw : w ∈ lefts x k l u q r)
      (h : v < w) : ¬(a v).Coprime (a w) := by
    obtain ⟨_,_,_,_,ht,_⟩ := lefts_spec p hv
    obtain ⟨_,_,hc,hx,_⟩ := lefts_spec p hw
    have hh : x < a (v+1) := by exact_mod_cast hl.trans_lt (in_strip.mp ht).1
    simpa using must_meet p.large (Nat.succ_pos v) hh hc hx.le h
  have hx : ¬(a i).Coprime (a j) := by
    rcases lt_trichotomy i j with e|e|e
    · exact meet i hi j hj e
    · subst j; omega
    · exact fun h ↦ meet j hj i hi e h.symm
  obtain ⟨t,ht,hd₁,hd₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
  have h₁ := ho i hi
  have h₂ := ho j hj
  have h₃ : t ≠ 2 := by rintro rfl; contradiction
  have hc : Nat.Coprime 2 t := (ht.coprime_iff_not_dvd.mpr fun hd ↦
    h₃ ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hd)).symm
  have hd : 2*t ∣ a j - a i := hc.mul_dvd_of_dvd_of_dvd (by omega) (Nat.dvd_sub hd₂ hd₁)
  have := Nat.le_of_dvd (by omega : 0 < a j - a i) hd
  have := ht.two_le
  omega

theorem charge_eq (S : Finset ℕ) (s : ℕ) (ε : ℝ) :
    ∑ i ∈ S, (cost s (a i) + ε) = ∑ n ∈ S.image a, (cost s n + ε) :=
  by rw [Finset.sum_image injective.injOn]

end
end Greedy373

/-! ## Successor bounds for odd terms and the general case -/

namespace Greedy373
open Real Finset Prime373 Sieve373 Chebyshev
noncomputable section

theorem fee_growth {x : ℝ} (hx : 3200000 ≤ x) (c v e : ℝ) (hc : 1 ≤ c)
    (hv : 0 ≤ v) (he : 0 < e) (_he' : e ≤ 1) (hu : 2*(1-e) ≤ c) :
    c*scale x * (exceptional x + (rounds (c*scale x) e + 1:ℝ)*(v * scale x^5)) ≤
      (c*(2100+((c-1)/e+1)*v))*scale x^11 := by
  let b := scale x
  have hs : 1 ≤ b := scale_ge hx
  have hc' := one_le_mul_of_one_le_of_one_le hc hs
  have h0 : 0 ≤ b := by linarith
  have h1 : 0 ≤ c := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (rounds_hi hc' he) (by positivity : 0 ≤ v*b^5)))
    (by positivity : 0 ≤ c*b))
  have h2 : b^7 ≤ b^11 := pow_le_pow_right₀ hs (by decide)
  have h3 : b^6 ≤ b^7 := pow_le_pow_right₀ hs (by decide)
  have h4 : b^7 - b^6 ≤ b^11 - b^7 := by
    have hz := mul_nonneg (show 0 ≤ b^6 by positivity) (sq_nonneg (b-1))
    nlinarith only [hz, pow_le_pow_right₀ hs (by decide : 8 ≤ 11)]
  have ha : (1-e)*(b^7-b^6) ≤ (c-1+e)*(b^11-b^7) :=
    mul_le_mul (by linarith) h4 (by linarith) (by linarith)
  have hh := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ c*v)
  unfold exceptional
  change c*b*(2100*b^10+((c*b-1)/e+1)*(v*b^5)) ≤ c*(2100+((c-1)/e+1)*v)*b^11
  field_simp
  have hcp : 0 < c := by linarith
  have hbp : 0 < b := by linarith
  apply (mul_le_mul_iff_right₀ (show 0 < c*b^6 by positivity)).mp
  linarith only [hh]

theorem fee_odd {x : ℝ} (hx : 3200000 ≤ x) :
    2.925*scale x * (exceptional x + (rounds (2.925*scale x) 0.2 + 1:ℝ)*(140 * scale x^5)) ≤
      0.00328*x := by
  have h := fee_growth hx 2.925 140 0.2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith only [h,scale_pow hx,pow_le_pow_right₀ (scale_ge hx) (by decide : 11 ≤ 20),hx]

theorem fee_six {x : ℝ} (hx : 3200000 ≤ x) :
    2.925*scale x * (exceptional x + (rounds (2.925*scale x) 0.09 + 1:ℝ)*(140 * scale x^5)) ≤
      0.00479*x := by
  have h := fee_growth hx 2.925 140 0.09 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith only [h,scale_pow hx,pow_le_pow_right₀ (scale_ge hx) (by decide : 11 ≤ 20),hx]

theorem fee_cover {x : ℝ} (hx : 3200000 ≤ x) :
    1.95*scale x * (exceptional x + (rounds (1.95*scale x) 0.06 + 1:ℝ)*(70 * scale x^5)) ≤
      6393 * scale x^11 := by
  have h := fee_growth hx 1.95 70 0.06 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  linarith only [h,one_le_pow₀ (scale_ge hx) (n:=11)]

theorem fee_top {x : ℝ} (hx : 3200000 ≤ x) :
    3*(1.95*scale x - 1)*exceptional x +
      (rounds (1.95*scale x) 0.04 + 1:ℝ)*((3*(1.95*scale x)-2)*(70*scale x^5)) ≤
      16121 * scale x^12 := by
  have h := fee_growth hx 1.95 70 0.04 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs := scale_ge hx
  have h0 : 0 ≤ scale x := by linarith
  unfold exceptional at h ⊢
  have hz := mul_nonneg (show 0 ≤ scale x^10 by positivity) (sq_nonneg (scale x-1))
  linarith only [h,hz,pow_le_pow_right₀ hs (by decide : 11 ≤ 12),one_le_pow₀ hs (n:=10),
    show 0 ≤ (rounds (1.95*scale x) 0.04 + 1:ℝ)*scale x^5 by positivity]

theorem disc {x : ℝ} (hx : 3200000 ≤ x) :
    1 + 1.116 * (1+log x) ≤ 23 * scale x^6 := by
  linarith only [log_hi hx,one_le_pow₀ (scale_ge hx) (n:=6)]

theorem disc_small {x : ℝ} (hx : 3200000 ≤ x) :
    1+1.116*(1+log x) ≤ 0.0000072*x := by
  linarith only [disc hx,scale_pow hx,hx,pow_le_pow_right₀ (scale_ge hx) (by decide : 6 ≤ 20)]

theorem band_high {a b x : ℝ} (hx : 3200000 ≤ x) (ha : x ≤ a) (hb : a ≤ b) :
    #(band a b)*log x ≤ 1.06*b-0.933*a := by
  have h0 : 0 < x := by linarith
  have h : #(band a b) * log x ≤ theta b - theta a := by
    rw [← band_sum hb, ← nsmul_eq_mul, ← Finset.sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨_,hl,_⟩ := (mem_band (by linarith) (by linarith)).mp hp
    exact log_le_log h0 (by linarith)
  linarith [theta_low (show 500000 ≤ a by linarith),theta_high (show 400000 ≤ b by linarith)]

theorem few_six {x : ℝ} (hx : 3200000 ≤ x) :
    #(band (1.5*x) (1.83*x)) * (0.7575 * √(log x)) ≤ 0.10604*x := by
  have h := band_high (a:=1.5*x) (b:=1.83*x) hx (by linarith) (by linarith)
  have hl := log_lo hx
  have hs : 3.86 ≤ √(log x) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have he : 3.86 * √(log x) ≤ log x := by nlinarith [sq_sqrt (by linarith : 0 ≤ log x)]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (#(band (1.5*x) (1.83*x))))]

end
end Greedy373

namespace Greedy373
open Real Finset Prime373 Sieve373
noncomputable section

theorem excess {X q r : ℕ} {l : ℝ} {S : Finset ℕ}
    (hq : 0 < q) (hd : q ∣ 6) (hl : 0 ≤ l) (hu : l ≤ X)
    (hs : S ⊆ strip l X q r) :
    ∑ n ∈ S, (cost 3 n - 1) ≤ 0.116 * (((X:ℝ)-l)/q) + (1+1.116*(1+log X)) := by
  let T := strip l X q r
  have hn (n) (h : n ∈ T) : 0 < n := by exact_mod_cast hl.trans_lt (in_strip.mp h).1
  have ht := (abs_le.mp (strip_count (r:=r) hl hu hq)).1
  have hm := mean3 (S:=T) (r:=r) hq hd hl hu
    fun n h ↦ ⟨(in_strip.mp h).1, (Nat.cast_lt.mp (in_strip.mp h).2.1).le, (in_strip.mp h).2.2⟩
  have he : ∑ n ∈ S, (cost 3 n - 1) ≤ ∑ n ∈ T, (cost 3 n - 1) :=
    sum_le_sum_of_subset_of_nonneg hs fun n h _ ↦ sub_nonneg.mpr (basic (hn n h))
  rw [sum_sub_distrib (s:=T),sum_const,nsmul_eq_mul] at he
  change -1 ≤ (#T:ℝ) - _ at ht
  linarith only [he,ht,hm]

theorem charge1 {X : ℕ} {S : Finset ℕ} (hx : 3200000 ≤ (X:ℝ))
    (hs : ∀ n ∈ S, 100/103*(X:ℝ) < n ∧ n < X ∧ ¬2 ∣ n)
    (gap : ∀ n ∈ S, ∀ m ∈ S, n < m → n + 6 ≤ m) :
    ∑ n ∈ S, (cost 2 n + 0.2) ≤ 0.01081 * X := by
  have h0 : 0 ≤ 100/103*(X:ℝ) := by positivity
  have h1 : 100/103*(X:ℝ) ≤ X := by linarith
  have hu := spread S (by decide : 0 < 6) h1
    (fun n h ↦ ⟨(hs n h).1.le,Nat.cast_le.mpr (hs n h).2.1.le⟩) gap
  have he := excess (S:=S) (r:=1) (by decide : 0 < 2) (by decide) h0 h1 fun n h ↦
    in_strip.mpr ⟨(hs n h).1,Nat.cast_lt.mpr (hs n h).2.1,
      show n%2=1 by have := (hs n h).2.2; omega⟩
  have hn (n) (h : n ∈ S) : 0 < n := by exact_mod_cast h0.trans_lt (hs n h).1
  refine (sum_le_sum (g := fun n ↦ 1.5 * (cost 3 n - 1) + 1.7)
    (fun n h ↦ by linarith [cost23 (hn n h)])).trans ?_
  rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat] at he hu
  linarith [disc_small hx]

theorem charge3 {X : ℕ} {S : Finset ℕ} (hx : 3200000 ≤ (X:ℝ))
    (hs : ∀ n ∈ S, 1.5/1.83*(X:ℝ) < n ∧ n < X ∧ 6 ∣ n) :
    ∑ n ∈ S, (cost 2 n + 0.09) ≤ 0.05304 * X := by
  have h0 : 0 ≤ 1.5/1.83*(X:ℝ) := by positivity
  have h1 : 1.5/1.83*(X:ℝ) ≤ X := by linarith
  have hu := same_mod (S:=S) (r:=0) (by decide : 0 < 6) h1 fun n h ↦
    ⟨(hs n h).1.le,Nat.cast_le.mpr (hs n h).2.1.le,Nat.modEq_zero_iff_dvd.mpr (hs n h).2.2⟩
  have hm := mean3 (S:=S) (r:=0) (by decide : 0 < 6) (by decide) h0 h1 fun n h ↦
    ⟨(hs n h).1,(hs n h).2.1.le,Nat.modEq_zero_iff_dvd.mpr (hs n h).2.2⟩
  refine (sum_le_sum (g := fun n ↦ 1.5 * cost 3 n + 0.09)
    (fun n h ↦ add_le_add (cost23 (by exact_mod_cast h0.trans_lt (hs n h).1)) le_rfl)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat] at hu hm
  linarith [disc_small hx]

theorem row1 {x k : ℕ} (p : Prefix x k) (hk : 0 < k) (he : a k = x) (hodd : ¬ 2 ∣ x) :
    100*a (k+1) < 103*x := by
  by_contra! h
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.big
  have he' : 1.03*(x:ℝ) ≤ a (k+1) := by
    have h' : 103*(x:ℝ) ≤ 100*a (k+1) := by exact_mod_cast h
    linarith
  let B := lefts x k x (1.03*x) 2 0
  have ho (i) (hi : i ∈ B) : ¬ 2 ∣ a i := by
    obtain ⟨hi,_,_,_,ht,_⟩ := lefts_spec p hi
    exact not_prev_dvd Nat.prime_two hi (Nat.modEq_zero_iff_dvd.mp (in_strip.mp ht).2.2)
  have hc : ∑ i ∈ B, (cost 2 (a i)+0.2) ≤ 0.01081*x := by
    rw [charge_eq]
    apply charge1 hx _ (odd_gap p le_rfl ho)
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,_,hl,ht,hg⟩ := lefts_spec p hi
    have h1 := (in_strip.mp ht).1
    have h2 : (100:ℝ)*a (i+1) < 103*a i := by exact_mod_cast hg.2.1 (ho i hi)
    exact ⟨by linarith,hl,ho i hi⟩
  have hu := transfer (s:=2) (r:=0) (W:=∅) (U:=2.925*scale x) (V:=140*scale x^5)
    p hk he le_rfl (by linarith : (x:ℝ) < 1.03*x) (by linarith) he'
    (by decide : 0 < 2) (by norm_num : (0:ℝ) < 0.2) (by norm_num : (0:ℝ) ≤ 0)
    (fun _ hn _ ↦ gp2 hn) (fun _ hn hl ↦ extreme2 hx hn (Nat.cast_le.mpr hl))
    (fun i hi t ht d hd h2 _ ↦ by
      rw [show d=2 by have := hd.two_le; omega]
      rcases mem_insert.mp hi with h|h
      · subst i; rwa [he]
      · exact ho i h)
    (fun i hi t ht hp ↦ by
      have hd := Nat.modEq_zero_iff_dvd.mp (in_strip.mp ht).2.2
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
      have := (in_strip.mp ht).1
      rw [← h2] at this
      norm_num at this
      have := p.big
      omega)
  change (1.03*(x:ℝ)-x)/(2:ℕ) ≤ (∑ i ∈ B, (cost 2 (a i)+0.2)) + _ + _ at hu
  norm_num only [Nat.cast_ofNat, card_empty, Nat.cast_zero, zero_mul,add_zero] at hu
  linarith only [hx,hu,hc,fee_odd hx]

theorem row3 {x k : ℕ} (p : Prefix x k) (hk : 0 < k) (he : a k = x) :
    100*a (k+1) < 183*x := by
  by_contra! h
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.big
  have he' : 1.83*(x:ℝ) ≤ a (k+1) := by
    have h' : 183*(x:ℝ) ≤ 100*a (k+1) := by exact_mod_cast h
    linarith
  let B := lefts x k (1.5*x) (1.83*x) 2 1
  have hc : ∑ i ∈ B, (cost 2 (a i)+0.09) ≤ 0.05304*x := by
    rw [charge_eq]
    apply charge3 hx
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,_,hl,ht,hg⟩ := lefts_spec p hi
    have h1 := (in_strip.mp ht).1
    have h3 : (a i:ℝ) < x := Nat.cast_lt.mpr hl
    have h4 : 2 ∣ a i := by
      by_contra he
      have h2 : (100:ℝ)*a (i+1) < 103*a i := by exact_mod_cast hg.2.1 he
      linarith
    have h5 : 3 ∣ a i := by
      by_contra he
      have hh : ¬a (i+1) ≤ 471 := by
        intro hl
        have : (a (i+1):ℝ) ≤ 471 := by exact_mod_cast hl
        linarith
      have h2 : (2:ℝ)*a (i+1) < 3*a i := by exact_mod_cast (hg.2.2.1 h4 he).resolve_right hh
      linarith
    have hh : ¬a (i+1) ≤ 471 := by
      intro hl
      have : (a (i+1):ℝ) ≤ 471 := by exact_mod_cast hl
      linarith
    have h6 : (100:ℝ)*a (i+1) < 183*a i := by exact_mod_cast hg.2.2.2.resolve_right hh
    exact ⟨by linarith,hl,by omega⟩
  have hu := transfer (s:=2) (r:=1) (W:=band (1.5*x) (1.83*x)) (U:=2.925*scale x) (V:=140*scale x^5)
    p hk he (by linarith : (x:ℝ) ≤ 1.5*x)
    (by linarith : 1.5*(x:ℝ) < 1.83*x) (by linarith) he'
    (by decide : 0 < 2) (by norm_num : (0:ℝ) < 0.09) (by positivity : 0 ≤ 0.7575*√(Real.log x))
    (fun _ hn _ ↦ gp2 hn) (fun _ hn hl ↦ extreme2 hx hn (Nat.cast_le.mpr hl))
    (fun i hi t ht d hd h2 htd ↦ by
      have hmod : t%2=1 := (in_strip.mp ht).2.2
      have := hd.two_le
      rw [show d=2 by omega] at htd
      omega)
    (fun i hi t ht hp ↦ by
      obtain ⟨hl,hu,_⟩ := in_strip.mp ht
      refine ⟨(mem_band (by positivity) (by positivity)).mpr ⟨hp,hl,hu.le⟩,?_⟩
      rcases mem_insert.mp hi with h|h
      · subst i
        exact R_log hx (pos hk) (by rw [he])
      · obtain ⟨hi,_,_,hx',_⟩ := lefts_spec p h
        exact R_log hx (pos hi) (Nat.cast_le.mpr hx'.le))
  change (1.83*(x:ℝ)-1.5*x)/(2:ℕ) ≤ (∑ i ∈ B, (cost 2 (a i)+0.09)) + _ + _ at hu
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [hx,hu,hc,fee_six hx, few_six hx]

end
end Greedy373

/-! ## Joint charging of two progressions -/

namespace Sieve373
open Real Finset
noncomputable section

/-- Pay one unit for every sifted odd integer. Sifted odd multiples of three
also pay the excess of the cost above one, with multiplicity three. -/
theorem band_pair {a b U V : ℝ} {P : Finset ℕ}
    (hp : GoodPrimes P 6) (hq : GoodPrimes P 2)
    {fee more : ℕ → ℝ} (hfee : ∀ t, 0 ≤ fee t) (hm : ∀ t, 0 ≤ more t)
    (hu : R P ≤ U) (hv : (2:ℝ)^#P ≤ V) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ sift P (strip a b 2 1), 1 ≤ fee t)
    (h3 : ∀ t ∈ sift P (strip a b 6 3), R P - 1 ≤ more t) :
    (b-a)/2 ≤ (∑ t ∈ strip a b 2 1, fee t) + 3 * (∑ t ∈ strip a b 6 3, more t) +
      (3*U-2)*V := by
  have hr := R_ge hp
  have h2 := sift_count (r:=1) ha hab (by decide : 0 < 2) hq
  have h6 := sift_count (r:=3) ha hab (by decide : 0 < 6) hp
  norm_num only [Nat.cast_ofNat] at h2 h6
  have h₁ := (sum_le_sum h).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦ hfee t)
  have h₃ := (sum_le_sum h3).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦ hm t)
  rw [sum_const, nsmul_eq_mul] at h₁ h₃
  have h4 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr hr)
  have h5 := mul_le_mul (by linarith : 3*R P-2 ≤ 3*U-2) hv (by positivity) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < R P by linarith)
  linarith only [h2,h4,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hr)]

set_option maxHeartbeats 1000000 in
theorem budget_pair {S : Finset ℕ} {a U V ε : ℝ} {P : ℕ → Finset ℕ}
    (f : ℕ → ℝ) {fee more : ℕ → ℝ} (ha : 0 ≤ a)
    (hfee : ∀ t, 0 ≤ fee t) (hm : ∀ t, 0 ≤ more t)
    (hp : ∀ i ∈ S, GoodPrimes (P i) 6)
    (hq : ∀ i ∈ S, GoodPrimes (P i) 2)
    (he : ∀ i ∈ S, a ≤ f i ∧ R (P i) ≤ U ∧ (2:ℝ)^#(P i) ≤ V)
    (hpays : ∀ i ∈ S, ∀ t ∈ sift (P i) (strip a (f i) 2 1), 1 ≤ fee t)
    (h : ∀ i ∈ S, ∀ t ∈ sift (P i) (strip a (f i) 6 3), R (P i)-1 ≤ more t ∨
      ∃ j ∈ S, f j = t ∧ R (P j)-1 + ε ≤ more t)
    (n : ℕ) (i : ℕ) (hi : i ∈ S) (hr : R (P i) ≤ 1 + (n+1:ℝ)*ε) :
    (f i-a)/2 ≤ (∑ t ∈ strip a (f i) 2 1, fee t) + 3*(∑ t ∈ strip a (f i) 6 3, more t) +
      (n+1:ℝ)*((3*U-2)*V) := by
  have extend (m i : ℕ) (hi : i ∈ S) (hr : R (P i) ≤ 1 + (m+1:ℝ)*ε)
      (b : ℝ) (hab : a ≤ b) (hb : b ≤ f i)
      (hprev : (b-a)/2 ≤ (∑ t ∈ strip a b 2 1, fee t) + 3*(∑ t ∈ strip a b 6 3, more t) +
        (m:ℝ)*((3*U-2)*V))
      (hmax : ∀ j ∈ S, b < f j → f j < f i → 1 + (m:ℝ)*ε ≤ R (P j)) :
      (f i-a)/2 ≤ (∑ t ∈ strip a (f i) 2 1, fee t) + 3*(∑ t ∈ strip a (f i) 6 3, more t) +
        (m+1:ℝ)*((3*U-2)*V) := by
    have hstep := band_pair (hp i hi) (hq i hi) hfee hm (he i hi).2.1
      (he i hi).2.2 (ha.trans hab) hb
    have hg : ∀ t ∈ sift (P i) (strip b (f i) 6 3), R (P i)-1 ≤ more t := by
      intro t ht
      obtain ⟨hs,ht⟩ := mem_filter.mp ht
      obtain ⟨hl,hu,hmod⟩ := in_strip.mp hs
      rcases h i hi t (mem_filter.mpr ⟨in_strip.mpr ⟨hab.trans_lt hl,hu,hmod⟩,ht⟩) with h | ⟨j,hj,he,hh⟩
      · exact h
      · linarith [hmax j hj (by rw [he]; exact hl) (by rw [he]; exact hu)]
    have hg2 : ∀ t ∈ sift (P i) (strip b (f i) 2 1), 1 ≤ fee t := by
      intro t ht
      obtain ⟨hs,ht⟩ := mem_filter.mp ht
      obtain ⟨hl,hu,hmod⟩ := in_strip.mp hs
      exact hpays i hi t (mem_filter.mpr ⟨in_strip.mpr ⟨hab.trans_lt hl,hu,hmod⟩,ht⟩)
    linarith only [hprev,hstep hg2 hg,strip_join (q:=2) (r:=1) hab hb hfee,
      strip_join (q:=6) (r:=3) hab hb hm]
  have hbase (m : ℕ) (i : ℕ) (hi : i ∈ S) (hr : R (P i) ≤ 1 + (m+1:ℝ)*ε)
      (hmax : ∀ j ∈ S, a < f j → f j < f i → 1 + (m:ℝ)*ε ≤ R (P j)) :
      (f i-a)/2 ≤ (∑ t ∈ strip a (f i) 2 1, fee t) + 3*(∑ t ∈ strip a (f i) 6 3, more t) +
        (m+1:ℝ)*((3*U-2)*V) := by
    have h₁ := R_ge (hp i hi)
    have h₂ : 0 ≤ 3*U-2 := by linarith [(he i hi).2.1]
    have h₃ : 0 ≤ V := le_trans (by positivity) (he i hi).2.2
    exact extend m i hi hr a le_rfl (he i hi).1 (by
      rw [sub_self,zero_div]
      exact add_nonneg (add_nonneg (sum_nonneg fun t _ ↦ hfee t)
        (mul_nonneg (by norm_num) (sum_nonneg fun t _ ↦ hm t))) (by positivity)) hmax
  induction n generalizing i with
  | zero =>
    apply hbase 0 i hi hr
    intro j hj _ _
    simpa using R_ge (hp j hj)
  | succ n ih =>
    let T := S.filter fun j ↦ f j < f i ∧ R (P j) ≤ 1 + ((n+1:ℕ):ℝ)*ε
    rcases T.eq_empty_or_nonempty with emp | ne
    · apply hbase (n+1) i hi hr
      intro j hj hl hu
      exact le_of_not_gt fun hg ↦ by
        have : j ∈ T := mem_filter.mpr ⟨hj,hu,hg.le⟩
        simp [emp] at this
    obtain ⟨j,hj,hmax⟩ := exists_max_image T f ne
    obtain ⟨hj,hlt,hcost⟩ := mem_filter.mp hj
    have hg := ih j hj (by simpa using hcost)
    refine extend (n+1) i hi hr (f j) ?_ hlt.le (by simpa using hg) ?_
    · exact (he j hj).1
    · intro k hk hl hu
      exact le_of_not_gt fun ht ↦ not_lt_of_ge (hmax k (mem_filter.mpr ⟨hk,hu,ht.le⟩)) hl

end
end Sieve373

namespace Greedy373
open Real Finset Prime373 Sieve373
noncomputable section

def whole (x k : ℕ) := lefts x k (1.03*x) (1.5*x) 2 1
def tip (x k : ℕ) := lefts x k (1.414*x) (1.5*x) 6 3
def charge (x k t : ℕ) : ℝ :=
  bill (whole x k) (fun i ↦ a (i+1)) (fun _ ↦ 1) t +
  bill (exits x k) a (fun _ ↦ 1) t + bill (band (1.03*x) (1.5*x)) id (fun _ ↦ 1) t

theorem charge_pos (x k t : ℕ) : 0 ≤ charge x k t :=
  add_nonneg (add_nonneg (bill_nonneg _ _ _ (fun _ _ ↦ zero_le_one) t)
    (bill_nonneg _ _ _ (fun _ _ ↦ zero_le_one) t)) (bill_nonneg _ _ _ (fun _ _ ↦ zero_le_one) t)

theorem capture_odd {x k i t : ℕ} (p : Prefix x k) (hi : 0 < i) (hik : i ≤ k)
    (hc : Cmp (a i)) (hx : a i ≤ x) (ht : t ∈ strip (1.03*x) (1.5*x) 2 1)
    (hsm : t < a (i+1)) (hco : Nat.Coprime t (a i)) : 1 ≤ charge x k t := by
  let W := band (1.03*x) (1.5*x)
  have h₁ := bill_nonneg (whole x k) (fun i ↦ a (i+1)) (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) t
  have h₂ := bill_nonneg (exits x k) a (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) t
  have h₃ := bill_nonneg W id (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) t
  change 1 ≤ _ + bill W id (fun _ ↦ 1) t
  by_cases hpr : Nat.Prime t
  · obtain ⟨hl,hu,_⟩ := in_strip.mp ht
    have hw : t ∈ W := (mem_band (by positivity) (by positivity)).mpr ⟨hpr,hl,hu.le⟩
    exact (bill_ge (site:=id) (price:=fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hw (t:=t) rfl).trans
      (le_add_of_nonneg_left (add_nonneg h₁ h₂))
  have h0 : 0 ≤ (x:ℝ) := Nat.cast_nonneg x
  rcases capture_cost p (by linarith : (x:ℝ) ≤ 1.03*x) (by linarith : 1.5*(x:ℝ) ≤ 4*x)
      hi hik hc hx ht hsm hco hpr with ⟨n,hn,he⟩ | ⟨j,hj,he⟩
  · exact (bill_ge (site:=a) (price:=fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hn he).trans
      ((le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃))
  · exact (bill_ge (site:=fun i ↦ a (i+1)) (price:=fun _ ↦ 1)
      (fun _ _ ↦ zero_le_one) (show j ∈ whole x k from hj) he).trans
      ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃))

theorem regular {x k i q r : ℕ} {l : ℝ} (p : Prefix x k) (hl : 1.03*x ≤ l)
    (hi : i ∈ lefts x k l (1.5*x) q r) :
    a i < x ∧ 2 ∣ a i ∧ l/1.83 < a i ∧ (¬3 ∣ a i → l/1.5 < a i) := by
  obtain ⟨_,_,_,hx,ht,hg⟩ := lefts_spec p hi
  have h1 := (in_strip.mp ht).1
  have h2 : (a i:ℝ) < x := Nat.cast_lt.mpr hx
  have h4 : 2 ∣ a i := by
    by_contra he
    have h3 : (100:ℝ)*a (i+1) < 103*a i := by exact_mod_cast hg.2.1 he
    linarith
  have hh : ¬a (i+1) ≤ 471 := by
    intro h
    have : (a (i+1):ℝ) ≤ 471 := by exact_mod_cast h
    have hb : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.big
    linarith
  have h6 : (100:ℝ)*a (i+1) < 183*a i := by exact_mod_cast hg.2.2.2.resolve_right hh
  refine ⟨hx,h4,(div_lt_iff₀ (by norm_num)).mpr (by linarith),?_⟩
  intro he
  have h3 : (2:ℝ)*a (i+1) < 3*a i := by exact_mod_cast (hg.2.2.1 h4 he).resolve_right hh
  exact (div_lt_iff₀ (by norm_num)).mpr (by linarith)

theorem tip_spec {x k i : ℕ} (p : Prefix x k) (hi : i ∈ tip x k) :
    a i < x ∧ 2 ∣ a i ∧ ¬ 3 ∣ a i ∧ 1414/1500*(x:ℝ) < a i := by
  have h0 : 0 ≤ (x:ℝ) := by positivity
  obtain ⟨hl,he,_,hf⟩ := regular p (by linarith : 1.03*(x:ℝ) ≤ 1.414*x) hi
  obtain ⟨hi',_,_,_,ht,_⟩ := lefts_spec p hi
  have hm : a (i+1)%6=3 := (in_strip.mp ht).2.2
  have hd := not_prev_dvd Nat.prime_three hi' (by omega : 3 ∣ a (i+1))
  have hm' := (div_lt_iff₀ (by norm_num : (0:ℝ) < 1.5)).mp (hf hd)
  exact ⟨hl,he,hd,by linarith⟩

theorem residue_charge {X : ℕ} {l : ℝ} {S : Finset ℕ} (hl : 0 ≤ l) (hu : l ≤ X)
    (hs : ∀ n ∈ S, l < n ∧ n < X ∧ 2 ∣ n ∧ ¬3 ∣ n) :
    (#S:ℝ) ≤ (X-l)/3 + 2 ∧
    ∑ n ∈ S, (cost 3 n - 1) ≤ 0.116 * ((X-l)/3) + 2*(1+1.116*(1+log X)) := by
  let A := S.filter fun n ↦ n%6=2
  let B := S.filter fun n ↦ ¬n%6=2
  have h2 : A ⊆ strip l X 6 2 := by
    intro n h
    obtain ⟨hn,he⟩ := mem_filter.mp h
    exact in_strip.mpr ⟨(hs n hn).1,Nat.cast_lt.mpr (hs n hn).2.1,he⟩
  have h4 : B ⊆ strip l X 6 4 := by
    intro n h
    obtain ⟨hn,he⟩ := mem_filter.mp h
    obtain ⟨h1,h3,h5,h6⟩ := hs n hn
    exact in_strip.mpr ⟨h1,Nat.cast_lt.mpr h3,show n%6=4 by omega⟩
  constructor
  · have ha := (abs_le.mp (strip_count (r:=2) hl hu (by decide : 0 < 6))).2
    have hb := (abs_le.mp (strip_count (r:=4) hl hu (by decide : 0 < 6))).2
    norm_num only [Nat.cast_ofNat] at ha hb
    have hc : (#A:ℝ)+#B = #S := by exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun n ↦ n%6=2)
    linarith only [ha,hb,hc,(Nat.cast_le (α:=ℝ)).mpr (card_le_card h2),
      (Nat.cast_le (α:=ℝ)).mpr (card_le_card h4)]
  · have ha := excess (by decide : 0 < 6) (by decide) hl hu h2
    have hb := excess (by decide : 0 < 6) (by decide) hl hu h4
    norm_num only [Nat.cast_ofNat] at ha hb
    rw [← sum_filter_add_sum_filter_not S (fun n ↦ n%6=2)]
    unfold A at ha
    unfold B at hb
    linarith only [ha,hb]

theorem tip_charge {x k : ℕ} (p : Prefix x k) :
    (#(tip x k):ℝ) ≤ 43/2250*x + 2 ∧
    ∑ i ∈ tip x k, (cost 3 (a i)-1) ≤ 0.116 * (43/2250*x) + 46*scale x^6 := by
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.big
  have h := residue_charge (X:=x) (S:=(tip x k).image a)
    (by positivity : 0 ≤ 1414/1500*(x:ℝ)) (by linarith) (by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨h1,h2,h3,h4⟩ := tip_spec p hi
      exact ⟨h4,h1,h2,h3⟩)
  rw [card_image_of_injective _ injective,sum_image injective.injOn] at h
  constructor <;> linarith [h.1,h.2,disc hx]

theorem whole_count {x k : ℕ} (p : Prefix x k) :
    (#(whole x k):ℝ) ≤ ((1-103/150)/3 + (1-103/183)/6)*x + 3 := by
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.big
  let S := (whole x k).image a
  let A := S.filter fun n ↦ ¬3 ∣ n
  let B := S.filter fun n ↦ ¬¬3 ∣ n
  have ha := (residue_charge (X:=x) (S:=A)
    (by positivity : 0 ≤ 103/150*(x:ℝ)) (by linarith) (by
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨h1,h2,_,h3⟩ := regular p le_rfl hi
      have hr := (div_lt_iff₀ (by norm_num : (0:ℝ) < 1.5)).mp (h3 hd)
      exact ⟨by linarith,h1,h2,hd⟩)).1
  have hb := same_mod (S:=B) (r:=0) (by decide : 0 < 6)
    (by linarith : 103/183*(x:ℝ) ≤ x) (by
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨h1,h2,h3,_⟩ := regular p le_rfl hi
      have hr := (div_lt_iff₀ (by norm_num : (0:ℝ) < 1.83)).mp h3
      exact ⟨by linarith,Nat.cast_le.mpr h1.le,Nat.modEq_zero_iff_dvd.mpr (by omega)⟩)
  have hc : (#A:ℝ)+#B = #S := by exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun n ↦ ¬3 ∣ n)
  have hd : #S = #(whole x k) := card_image_of_injective _ injective
  rw [hd] at hc
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [ha,hb,hc]

end
end Greedy373

/-! ## Coprimality witnesses from the upper interval -/

namespace Greedy373
open Real Finset Prime373 Sieve373
noncomputable section

structure Block (x k : ℕ) : Prop where
  pref : Prefix x k
  hk : 0 < k
  he : a k = x
  ht : ¬3 ∣ x
  htop : 1.5*(x:ℝ) ≤ a (k+1)

theorem Block.free {x k i : ℕ} (p : Block x k) (hi : i ∈ insert k (tip x k)) :
    ¬3 ∣ a i := by
  rcases mem_insert.mp hi with h|h
  · subst i; rw [p.he]; exact p.ht
  exact (tip_spec p.pref h).2.2.1

theorem small_divisor {t n : ℕ} (he : t%2=1) (hn : ¬3 ∣ n)
    (d : ℕ) (hd : Nat.Prime d) (hle : d ≤ 3) (hdt : d ∣ t) : ¬d ∣ n := by
  have := hd.two_le
  rcases (show d=2 ∨ d=3 by omega) with h|h
  · subst d; omega
  · rwa [h]

theorem tip_not_prime {x t : ℕ} (hx : 3200000 ≤ (x:ℝ))
    (ht : t ∈ strip (1.414*x) (1.5*x) 6 3) : ¬Nat.Prime t := by
  intro hp
  have he : t%6=3 := (in_strip.mp ht).2.2
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (by omega : 3 ∣ t)
  have h := (in_strip.mp ht).1
  rw [← h3,Nat.cast_ofNat] at h
  linarith

theorem tip_lower {x k : ℕ} (p : Block x k) :
    0.01211*x ≤ 1.06*(#(tip x k):ℝ) + 6439*scale x^11 := by
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.pref.big
  have hu := transfer (s:=3) (r:=3) (W:=∅) (U:=1.95*scale x) (V:=70*scale x^5)
    p.pref p.hk p.he (by linarith : (x:ℝ) ≤ 1.414*x)
    (by linarith : 1.414*(x:ℝ) < 1.5*x) (by linarith) p.htop
    (by decide : 0 < 6) (by norm_num : (0:ℝ) < 0.06) (by norm_num : (0:ℝ) ≤ 0)
    (fun _ hn _ ↦ gp3 hn (by decide)) (fun _ hn hl ↦ extreme3 hx hn (Nat.cast_le.mpr hl))
    (fun i hi t ht ↦ small_divisor (by
      have hm : t%6=3 := (in_strip.mp ht).2.2
      omega) (p.free hi))
    (fun _ _ _ ht hp ↦ False.elim (tip_not_prime hx ht hp))
  change (1.5*(x:ℝ)-1.414*x)/(6:ℕ) ≤ (∑ i ∈ tip x k, (cost 3 (a i)+0.06)) + _ + _ at hu
  norm_num only [Nat.cast_ofNat,card_empty,Nat.cast_zero,zero_mul,add_zero] at hu
  have hh := (tip_charge p.pref).2
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  linarith only [hx,hu,hh,fee_cover hx,pow_le_pow_right₀ (scale_ge hx) (by decide : 6 ≤ 11)]

theorem avoid_one {x t r : ℕ} {T : ℝ} {S : Finset ℕ} (hx : 3200000 ≤ (x:ℝ))
    (ht : 0 < t) (htu : (t:ℝ) ≤ 1.5*x) (htodd : t%2=1)
    (hc : cost 3 t ≤ T)
    (hs : ∀ n ∈ S, n ∈ strip (707/750*x) x 6 r ∧ ¬ 3 ∣ n ∧ ¬ t.Coprime n) :
    T*(#S:ℝ) ≤ (T-1)*(43/4500*x) + T*(1+140*scale x^5) := by
  let A := strip (707/750*x) x 6 r
  let B := sift (Factors 3 t) A
  have hd : Disjoint S B := by
    refine disjoint_left.mpr fun n hn h ↦ ?_
    exact (hs n hn).2.2 (sift_coprime ht (mem_filter.mp h).2
      (fun d hd hu hdn hdt ↦ small_divisor htodd (hs n hn).2.1 d hd hu hdt hdn)).symm
  have hu : S ∪ B ⊆ A := union_subset (fun n h ↦ (hs n h).1) (filter_subset _ _)
  have hcard := card_le_card hu
  rw [card_union_of_disjoint hd] at hcard
  have hreal : (#S:ℝ)+#B ≤ #A := by exact_mod_cast hcard
  have ha : 0 ≤ 707/750*(x:ℝ) := by positivity
  have hb : 707/750*(x:ℝ) ≤ x := by linarith
  have h₁ := (abs_le.mp (strip_count (r:=r) ha hb (by decide : 0 < 6))).2
  have h₂ := sift_count (r:=r) ha hb (by decide : 0 < 6) (gp3 ht (by decide))
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have ht0 := zero_le_one.trans ((basic ht).trans hc)
  have h₃ : ((x:ℝ)-707/750*x)/6 ≤ T*((#B:ℝ)+140*scale x^5) :=
    h₂.trans (mul_le_mul hc (add_le_add le_rfl (extremeV hx ht htu)) (by positivity) ht0)
  change (#A:ℝ) - _ ≤ 1 at h₁
  linarith only [mul_le_mul_of_nonneg_left hreal ht0,
    mul_le_mul_of_nonneg_left h₁ ht0,h₃]

theorem avoid_tip {x k t : ℕ} {T : ℝ} (p : Block x k)
    (ht : 0 < t) (htu : (t:ℝ) ≤ 1.5*x) (htodd : t%2=1)
    (hc : cost 3 t ≤ T) (h : ∀ i ∈ tip x k, ¬t.Coprime (a i)) :
    T*(#(tip x k):ℝ) ≤ (T-1)*(43/2250*x) + T*(2+280*scale x^5) := by
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.pref.big
  let S := (tip x k).image a
  let A := S.filter fun n ↦ n%6=2
  let B := S.filter fun n ↦ ¬n%6=2
  have ha := avoid_one (S:=A) (r:=2) hx ht htu htodd hc (by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨h1,_,h3,h4⟩ := tip_spec p.pref hi
    exact ⟨in_strip.mpr ⟨by linarith,Nat.cast_lt.mpr h1,he⟩,h3,h i hi⟩)
  have hb := avoid_one (S:=B) (r:=4) hx ht htu htodd hc (by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨h1,h2,h3,h4⟩ := tip_spec p.pref hi
    exact ⟨in_strip.mpr ⟨by linarith,Nat.cast_lt.mpr h1,show a i%6=4 by omega⟩,h3,h i hi⟩)
  have hs : (#A:ℝ)+#B = #S := by exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun n ↦ n%6=2)
  rw [show #S = #(tip x k) from card_image_of_injective _ injective] at hs
  rw [← hs]
  linarith only [ha,hb]

theorem late {x : ℝ} (hx : 3200000 ≤ x) (h : 20000000000 ≤ x) :
    1.5 ≤ scale x ∧ 23 ≤ log x := by
  have hs := scale_ge hx
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by linarith)
    linarith [scale_pow hx]
  have h0 := log_le_log (by norm_num : (0:ℝ) < 2^10*5^10)
    (by norm_num; linarith : (2:ℝ)^10*5^10 ≤ x)
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h0
  norm_num at h0
  linarith [log_two_gt_d9,Prime373.log5.1]

theorem tip_hits {x k t : ℕ} (p : Block x k) (ht : 0 < t)
    (htu : (t:ℝ) ≤ 1.5*x) (htodd : t%2=1)
    (hc : 20000000000 ≤ (x:ℝ) → cost 3 t ≤ 2.38) :
    ∃ i ∈ tip x k, t.Coprime (a i) := by
  by_contra! h
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.pref.big
  have hs := scale_ge hx
  have h₀ := one_le_pow₀ hs (n:=11)
  have h₁ := pow_le_pow_right₀ hs (by decide : 5 ≤ 11)
  have h₂ := scale_pow hx
  have h₃ := tip_lower p
  have havoid := fun {T} (hh : cost 3 t ≤ T) ↦ avoid_tip p ht htu htodd hh h
  rcases lt_or_ge (x:ℝ) 24000000 with h4|h4
  · have ht' := havoid ((capT ht).1 (by linarith))
    linarith only [ht',h₀,h₁,h₂,h₃,pow_le_pow_right₀ hs (by decide : 11 ≤ 20)]
  have hs0 : 0 ≤ scale x := by linarith
  have gain {u : ℝ} (hu : 0 ≤ u) (hg : u ≤ scale x) : u^9*scale x^11 ≤ scale x^20 := by
    rw [show 20=9+11 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hg _) (by positivity)
  rcases lt_or_ge (x:ℝ) 20000000000 with h5|h5
  · have h6 : 1.1 ≤ scale x := by
      apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) hs0
      linarith
    have ht' := havoid ((capT ht).2 (by linarith))
    linarith only [ht',h₀,h₁,h₂,h₃,gain (by norm_num) h6]
  have ht' := havoid (hc h5)
  linarith only [ht',h₀,h₁,h₂,h₃,gain (by norm_num) (late hx h5).1]

end
end Greedy373

/-! ## Combining the two intervals and closing the induction -/

namespace Greedy373
open Real Finset Prime373 Sieve373
noncomputable section

/- The cost bands of the 3 mod 6 choices also capture the odd tests
coprime to their respective predecessors. -/
set_option maxHeartbeats 1800000 in
theorem charge_top {x k : ℕ} (p : Block x k) :
    0.043*(x:ℝ) ≤ (∑ t ∈ strip (1.414*x) (1.5*x) 2 1, charge x k t) +
      0.009*x + 16121*scale x^12 := by
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.pref.big
  have hs := scale_ge hx
  let U := 1.95 * scale x
  let V := 70 * scale x^5
  let B := tip x k
  let S := insert k B
  let f (i : ℕ) := if i=k then 1.5*(x:ℝ) else (a (i+1):ℝ)
  let price (i : ℕ) := cost 3 (a i) - 1 + 0.04
  let more (t : ℕ) := bill B (fun i ↦ a (i+1)) price t +
    bill (exits x k) a (fun _ ↦ U-1) t
  have hU : 0 ≤ U-1 := by unfold U; linarith
  have hB (i) (hi : i ∈ B) : 0 < i ∧ i < k ∧ Cmp (a i) ∧ a i < x ∧
      a (i+1) ∈ strip (1.414*x) (1.5*x) 6 3 ∧ Good (a i) (a (i+1)) := lefts_spec p.pref hi
  have hS (i) (hi : i ∈ S) :
      0 < i ∧ i ≤ k ∧ Cmp (a i) ∧ a i ≤ x ∧ 1.414*x ≤ f i ∧ f i ≤ 1.5*x ∧ f i ≤ a (i+1) := by
    rcases mem_insert.mp hi with h|h
    · subst i
      exact ⟨p.hk,le_rfl,p.he.symm ▸ p.pref.comp,p.he.le,by simp [f]; linarith,by simp [f],
        by simpa [f] using p.htop⟩
    · obtain ⟨hi,hik,hc,hx,ht,_⟩ := hB _ h
      obtain ⟨h₁,h₂,_⟩ := in_strip.mp ht
      simp only [f, if_neg hik.ne]
      exact ⟨hi,hik.le,hc,hx.le,h₁.le,h₂.le,le_rfl⟩

  have hpB (i) (hi : i ∈ B) : 0 ≤ price i := by
    unfold price
    linarith [basic (s:=3) (pos (hB i hi).1)]
  have hn (t) := bill_nonneg B (fun i ↦ a (i+1)) price hpB t
  have hd (t) := bill_nonneg (exits x k) a (fun _ ↦ U-1) (fun _ _ ↦ hU) t
  have hm (t : ℕ) : 0 ≤ more t := add_nonneg (hn t) (hd t)
  have hh (i) (hi : i ∈ S) :
      1.414*x ≤ f i ∧ R (Factors 3 (a i)) ≤ U ∧ (2:ℝ)^#(Factors 3 (a i)) ≤ V :=
    ⟨(hS i hi).2.2.2.2.1,extreme3 hx (pos (hS i hi).1) (Nat.cast_le.mpr (hS i hi).2.2.2.1)⟩
  have hone (i) (hi : i ∈ S) (t) (ht : t ∈ sift (Factors 3 (a i)) (strip (1.414*x) (f i) 2 1)) :
      1 ≤ charge x k t := by
    obtain ⟨hi0,hik,hcomp,hix,_,hule,hnext⟩ := hS i hi
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    obtain ⟨hlt,htu,hmod⟩ := in_strip.mp ht
    have hc := sift_coprime (pos hi0) ht' (small_divisor (show t%2=1 from hmod) (p.free hi))
    exact capture_odd p.pref hi0 hik hcomp hix (in_strip.mpr ⟨by linarith,htu.trans_le hule,hmod⟩)
      (by exact_mod_cast htu.trans_le hnext) hc
  have hpay (i) (hi : i ∈ S) (t) (ht : t ∈ sift (Factors 3 (a i)) (strip (1.414*x) (f i) 6 3)) :
      R (Factors 3 (a i))-1 ≤ more t ∨
        ∃ j ∈ S, f j = t ∧ R (Factors 3 (a j))-1 + 0.04 ≤ more t := by
    obtain ⟨hi0,hik,hcomp,hix,_,hule,hnext⟩ := hS i hi
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    obtain ⟨hlt,htu,hmod⟩ := in_strip.mp ht
    have htest : t ∈ strip (1.414*x) (1.5*x) 6 3 := in_strip.mpr ⟨hlt,htu.trans_le hule,hmod⟩
    have hodd : t%2=1 := by have : t%6=3 := hmod; omega
    have hco := sift_coprime (pos hi0) ht' (small_divisor hodd (p.free hi))
    have hsm : t < a (i+1) := by exact_mod_cast htu.trans_le hnext
    rcases capture_cost p.pref (by linarith) (by linarith) hi0 hik hcomp hix
      htest hsm hco (tip_not_prime hx htest) with ⟨n,hmem,he⟩ | ⟨j,hmem,he⟩
    · have h₄ := bill_ge (site:=a) (price:=fun _ ↦ U-1) (fun _ _ ↦ hU) hmem he
      exact Or.inl ((sub_le_sub_right (hh i hi).2.1 1).trans
        (h₄.trans (le_add_of_nonneg_left (hn t))))
    · have h₄ := bill_ge (site:=fun i ↦ a (i+1)) hpB hmem he
      have hne := (hB j hmem).2.1.ne
      exact Or.inr ⟨j,mem_insert_of_mem hmem,by simp [f,hne,he],
        h₄.trans (le_add_of_nonneg_right (hd t))⟩
  have hsum := budget_pair (S:=S) (P:=fun i ↦ Factors 3 (a i)) f (by positivity)
    (charge_pos x k) hm
    (fun i hi ↦ gp3 (pos (hS i hi).1) (by decide))
    (fun i hi ↦ gp3 (pos (hS i hi).1) (by decide))
    hh hone hpay (rounds U 0.04) k (mem_insert_self _ _)
    ((hh k (mem_insert_self _ _)).2.1.trans (rounds_lo (by norm_num)))
  rw [show f k = 1.5*x by simp [f]] at hsum
  let T := strip (1.414*x) (1.5*x) 6 3
  have h₁ := bill_sum B T (fun i ↦ a (i+1)) price hpB
  have h₂ := bill_sum (exits x k) T a (fun _ ↦ U-1) (fun _ _ ↦ hU)
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (exits_card p.pref) hU)
  have h₄ : 3 * (∑ i ∈ B, price i) ≤ 0.009*x := by
    obtain ⟨h1,h2⟩ := tip_charge p.pref
    unfold B price
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    linarith only [hx,h1,h2,scale_pow hx,pow_le_pow_right₀ hs (by decide : 6 ≤ 20)]
  have hc : 3*(U-1)*exceptional x + (rounds U 0.04 + 1:ℝ)*((3*U-2)*V) ≤ 16121 * scale x^12 :=
    fee_top hx
  unfold more at hsum
  rw [sum_add_distrib] at hsum
  unfold T at h₁ h₃
  linarith only [hsum,h₁,h₃,h₄,hc]

end
end Greedy373

namespace Greedy373
open Real Finset Prime373 Sieve373
noncomputable section

theorem charge_bottom {x k : ℕ} (p : Block x k) :
    0.192*(x:ℝ) ≤ (∑ t ∈ strip (1.03*x) (1.414*x) 2 1, charge x k t) + 1 +
    (if 20000000000 ≤ (x:ℝ) then 0.0162*(x:ℝ) else 0) := by
  let S := strip (1.03*x) (1.414*x) 2 1
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.pref.big
  have h0 : 0 ≤ 1.03*(x:ℝ) := by positivity
  have h1 : 1.03*(x:ℝ) ≤ 1.414*x := by linarith
  have hcount := (abs_le.mp (strip_count (r:=1) h0 h1 (by decide : 0 < 2))).1
  simp only [Nat.cast_ofNat] at hcount
  change -1 ≤ (#S:ℝ) - _ at hcount
  have htpos (t) (ht : t ∈ S) : 0 < t := by exact_mod_cast h0.trans_lt (in_strip.mp ht).1
  have hclaim (t) (ht : t ∈ S) (hc : 20000000000 ≤ (x:ℝ) → cost 3 t ≤ 2.38) :
      1 ≤ charge x k t := by
    obtain ⟨hl,hu,hm⟩ := in_strip.mp ht
    obtain ⟨i,hi,hco⟩ := tip_hits p (htpos t ht) (by linarith) hm hc
    obtain ⟨hi0,hik,hcomp,hix,htip,_⟩ := lefts_spec p.pref hi
    have hs : t < a (i+1) := by exact_mod_cast hu.trans (in_strip.mp htip).1
    exact capture_odd p.pref hi0 hik.le hcomp hix.le (in_strip.mpr ⟨hl,by linarith,hm⟩) hs hco
  change _ ≤ (∑ t ∈ S, charge x k t) + 1 + _
  split
  case isFalse h =>
    have hs := sum_le_sum (s:=S) (fun t ht ↦ hclaim t ht (fun e ↦ False.elim (h e)))
    rw [sum_const,nsmul_eq_mul] at hs
    linarith only [hs,hcount]
  case isTrue h =>
    have hw : ∀ t ∈ S, (1.38:ℝ) ≤ 1.38*charge x k t + (cost 3 t-1) := by
      intro t ht
      rcases le_or_gt (cost 3 t) 2.38 with hh|hh
      · linarith [hclaim t ht (fun _ ↦ hh),basic (s:=3) (htpos t ht)]
      · linarith [charge_pos x k t]
    have hs := sum_le_sum hw
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hs
    let X := ⌈1.414*(x:ℝ)⌉₊
    have hl : 1.414*(x:ℝ) ≤ X := Nat.le_ceil _
    have hu : (X:ℝ) < 1.414*x+1 := Nat.ceil_lt_add_one (by positivity)
    have hsub : S ⊆ strip (1.03*x) X 2 1 := by
      intro t ht
      obtain ⟨h₁,h₂,h₃⟩ := in_strip.mp ht
      exact in_strip.mpr ⟨h₁,h₂.trans_le hl,h₃⟩
    have hm := excess (by decide : 0 < 2) (by decide) h0 (h1.trans hl) hsub
    simp only [Nat.cast_ofNat] at hm
    have hd := disc_small (show 3200000 ≤ (X:ℝ) by linarith)
    linarith only [h,hu,hs,hm,hd,hcount]

theorem total_charge {x k : ℕ} (p : Prefix x k) :
    (∑ t ∈ strip (1.03*x) (1.5*x) 2 1, charge x k t) ≤
      ((1-103/150)/3+(1-103/183)/6)*x + 3 + exceptional x +
      #(band (1.03*x) (1.5*x)) := by
  let T := strip (1.03*x) (1.5*x) 2 1
  have h₁ := bill_sum (whole x k) T (fun i ↦ a (i+1)) (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  have h₂ := bill_sum (exits x k) T a (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  have h₃ := bill_sum (band (1.03*x) (1.5*x)) T id (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  rw [sum_const,nsmul_eq_mul,mul_one] at h₁ h₂ h₃
  unfold charge
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add (h₁.trans (whole_count p)) (h₂.trans (exits_card p))) h₃

theorem impossible {x k : ℕ} (p : Block x k) : False := by
  have hx : 3200000 ≤ (x:ℝ) := by exact_mod_cast p.pref.big
  have hj := strip_join (q:=2) (r:=1) (show 1.03*(x:ℝ) ≤ 1.414*x by linarith)
    (show 1.414*(x:ℝ) ≤ 1.5*x by linarith) (charge_pos x k)
  have ht := charge_top p
  have hb := charge_bottom p
  have hc := total_charge p.pref
  have hh := band_high (a:=1.03*x) (b:=1.5*x) hx (by linarith) (by linarith)
  have hp0 := Nat.cast_nonneg (α:=ℝ) (#(band (1.03*x) (1.5*x)))
  have hs := scale_ge hx
  have hsc := scale_pow hx
  have hr : exceptional x ≤ 0.000657*x := by
    unfold exceptional
    linarith [pow_le_pow_right₀ hs (by decide : 10 ≤ 20)]
  split at hb
  case isFalse h =>
    have hh' := mul_le_mul_of_nonneg_left (log_lo hx) hp0
    linarith only [hx,hj,ht,hb,hc,hh,hh',hr,hsc,pow_le_pow_right₀ hs (by decide : 12 ≤ 20)]
  case isTrue h =>
    have hh' := mul_le_mul_of_nonneg_left (late hx h).2 hp0
    have hg : 1.5^8 * scale x^12 ≤ scale x^20 := by
      rw [show 20=8+12 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (late hx h).1 _) (by positivity)
    linarith only [hx,hj,ht,hb,hc,hh,hh',hr,hsc,hg]

theorem row2 {x k : ℕ} (p : Prefix x k) (hk : 0 < k) (he : a k = x)
    (h3 : ¬3 ∣ x) : 2*a (k+1) < 3*x := by
  by_contra! h
  have hh : 3*(x:ℝ) ≤ 2*a (k+1) := by exact_mod_cast h
  exact impossible ⟨p,hk,he,h3,by linarith⟩

theorem all_good (hf : FiniteClaim) : AllGood := by
  have aux (x : ℕ) : ∀ k, 0 < k → a k = x → Cmp x → Good x (a (k+1)) := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
    intro k hk he hc
    rcases le_or_gt x 3200000 with h|h
    · subst x
      exact hf.1 k hk h hc
    have p : Prefix x k := by
      refine ⟨by omega,h.le,hc,?_,?_⟩
      · intro i hi hik e
        exact hik.ne (injective (e.trans he.symm))
      · intro i hi hik hc hlt
        exact ih _ hlt i hi rfl hc
    have hr := row3 p hk he
    exact ⟨by omega,row1 p hk he,fun _ h3 ↦ Or.inl (row2 p hk he h3),Or.inl hr⟩
  exact fun n hn hc ↦ aux (a n) n hn rfl hc

end
end Greedy373

/-! ## The eleven primes and the exact statement -/

namespace Intro372
/- Based on the A373390 list model in statements/oeis-a372078.lean and
   reductions/oeis-a372078.R1.lean (Apache-2.0). -/

open OMA.S_oeis_a372078

private def eligible (v : ℕ) (tail : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∉ v :: tail ∧ x.Coprime v ∧ ∃ y ∈ tail, ¬ x.Coprime y

private theorem next_of_least {v : ℕ} {tail : List ℕ} {x : ℕ}
    (hx : eligible v tail x) (hm : ∀ z < x, ¬ eligible v tail z) :
    next (v :: tail) = x := by
  let s := {z | eligible v tail z}
  change sInf s = x
  apply Nat.le_antisymm (Nat.sInf_le (s := s) hx)
  exact le_of_not_gt fun h => hm _ h (Nat.sInf_mem (s := s) ⟨x, hx⟩)

-- Within the certificate's range, the pool contains exactly the unused values.
private def valid (l pool : List ℕ) (common : ℕ) : Prop :=
  pool.Pairwise (· < ·) ∧
    (∀ z, 0 < z → z < 512 → (z ∈ pool ↔ z ∉ l)) ∧ ∀ y ∈ l, y ∣ common

private theorem valid_cons {l pool : List ℕ} {common : ℕ} (h : valid l pool common) (x : ℕ) :
    valid (x :: l) (pool.erase x) (common.lcm x) := by
  refine ⟨List.Pairwise.erase x h.1, ?_, ?_⟩
  · intro z hp hz
    have nd : pool.Nodup := h.1.imp Nat.ne_of_lt
    rw [nd.mem_erase_iff, h.2.1 z hp hz, List.mem_cons, not_or]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.dvd_lcm_right _ _
    · exact (h.2.2 _ hy).trans (Nat.dvd_lcm_left _ _)

-- Check only the as-yet unused candidates preceding x in the sorted pool.
private def scan (v common x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if y = x then true else
      (!decide (y.Coprime v) || decide (y.Coprime common)) && scan v common x ys

private theorem scan_sound {v common x : ℕ} {pool : List ℕ}
    (hs : pool.Pairwise (· < ·)) (ok : scan v common x pool) :
    x ∈ pool ∧ ∀ z ∈ pool, z < x → ¬ z.Coprime v ∨ z.Coprime common := by
  induction pool with
  | nil => simp [scan] at ok
  | cons y ys ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    by_cases he : y = x
    · subst y
      refine ⟨List.mem_cons_self, ?_⟩
      intro z hz hzx
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact False.elim (Nat.lt_asymm hzx (hhead _ hz))
    · rw [scan, if_neg he] at ok
      obtain ⟨hr, hrest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hx, hm⟩ := ih htail hrest
      refine ⟨List.mem_cons_of_mem _ hx, ?_⟩
      intro z hz hzx
      rcases List.mem_cons.mp hz with rfl | hz
      · simpa using hr
      · exact hm _ hz hzx

private def stepOK (v : ℕ) (tail pool : List ℕ) (common x : ℕ) : Bool :=
  decide (0 < x ∧ x < 512) && decide (x.Coprime v) &&
    tail.any (fun y => !decide (x.Coprime y)) && scan v common x pool

private theorem step_sound {v common x : ℕ} {tail pool : List ℕ}
    (h : valid (v :: tail) pool common) (ok : stepOK v tail pool common x) :
    next (v :: tail) = x := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨hp, hb⟩, hc⟩, hw⟩, hm⟩ := ok
  obtain ⟨hx, hmin⟩ := scan_sound h.1 hm
  apply next_of_least ⟨hp, (h.2.1 _ hp hb).mp hx, hc, hw⟩
  rintro z hz ⟨hzp, fresh, cp, y, hy, hnon⟩
  rcases hmin z ((h.2.1 _ hzp (hz.trans hb)).mpr fresh) hz with hn | hcop
  · exact hn cp
  · exact hnon (hcop.of_dvd_right (h.2.2 y (List.mem_cons_of_mem _ hy)))

private def verify (v : ℕ) (tail pool : List ℕ) (common : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => stepOK v tail pool common x &&
      verify x (v :: tail) (pool.erase x) (common.lcm x) xs

private theorem verify_sound {xs : List ℕ} {k v common : ℕ} {tail pool : List ℕ}
    (hs : L k = v :: tail) (hv : valid (v :: tail) pool common)
    (ok : verify v tail pool common xs) :
    L (k + xs.length) = xs.reverse ++ (v :: tail) := by
  induction xs generalizing k v pool common tail with
  | nil => simpa using hs
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := Bool.and_eq_true_iff.mp ok
    have hs' : L (k+1) = x :: v :: tail := by
      change next (L k) :: L k = _
      rw [hs, step_sound hv hx]
    have he := ih hs' (valid_cons hv x) hxs
    rw [List.length_cons, List.reverse_cons, List.append_assoc]
    rw [show k + (xs.length + 1) = k+1+xs.length by omega]
    exact he

private def seedPool := List.range' 4 508

private theorem seed_valid : valid [3,2,1] seedPool 6 := by
  refine ⟨List.pairwise_lt_range' 1, ?_, ?_⟩
  · intro z hp hz
    simp only [seedPool, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp

private theorem length_L (k : ℕ) : (L k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (L k).length + 1 = _
    omega

private theorem prefix_L {i k : ℕ} (h : i ≤ k) : (L i).reverse <+: (L k).reverse := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih =>
    change (L i).reverse <+: (next (L k) :: L k).reverse
    simpa using (List.prefix_append_of_prefix (l₃ := [next (L k)]) ih)

private def entries : List ℕ := [
  4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, 39, 11, 13, 24,
  55, 26, 33, 28, 45, 32, 51, 38, 17, 19, 30, 77, 34, 57, 40, 63, 44, 65, 36, 85, 42, 95,
  46, 75, 23, 48, 91, 50, 69, 52, 81, 56, 87, 62, 29, 31, 54, 115, 58, 93, 64, 99, 68,
  105, 74, 117, 37, 60, 119, 66, 125, 72, 121, 70, 111, 76, 123, 80, 41, 78, 133, 82, 129,
  88, 43, 84, 143, 86, 135, 92, 141, 98, 47, 90, 161, 94, 145, 96, 155, 102, 169, 100,
  147, 104, 153, 106, 165, 53, 108, 175, 114, 185, 112, 159, 110, 171, 116, 177, 122, 59,
  61, 118, 183, 124, 187, 120, 203, 128, 189, 130, 201, 136, 67, 126, 205, 132, 215, 134,
  195, 142, 207, 71, 138, 209, 140, 213, 146, 217, 73, 144, 221, 148, 219, 152, 225, 154,
  235, 156, 245, 158, 231, 79, 150, 247, 160, 237, 164, 243, 166, 253, 83, 162, 259, 170,
  249, 172, 255, 176, 261, 178, 265, 89, 168, 275, 174, 287, 180, 289, 182, 267, 184, 273,
  188, 279, 190, 291, 196, 97, 186, 295, 192, 299, 194, 285, 202, 297, 101, 198, 301, 200,
  303, 206, 305, 103, 204, 319, 208, 309, 212, 315, 214, 323, 107, 210, 341, 216, 325,
  218, 321, 109, 220, 327, 224, 333, 226, 329, 113, 222, 335, 228, 343, 230, 339, 232,
  345, 236, 351, 238, 355, 234, 361, 240, 371, 242, 357, 244, 363, 248, 365, 246, 377,
  250, 369, 254, 375, 127, 252, 391, 256, 381, 260, 387, 262, 385, 131, 258, 395, 264,
  403, 266, 393, 268, 399, 272, 405, 274, 407, 137, 270, 413, 276, 415, 278, 411, 139,
  280, 417, 284, 423, 286, 425, 282, 427, 288, 437, 290, 429, 292, 435, 296, 441, 298,
  445, 149, 294, 451, 300, 469, 302, 447, 151, 304, 453, 308, 459, 310, 471, 316, 157, 306]

private def firstIndex : ℕ → ℕ
  | 5 => 7
  | 7 => 8
  | 11 => 22
  | 13 => 23
  | 17 => 33
  | 19 => 34
  | 23 => 49
  | 29 => 59
  | 31 => 60
  | 37 => 71
  | 41 => 83
  | 43 => 89
  | 47 => 97
  | 53 => 112
  | 59 => 124
  | 61 => 125
  | 67 => 137
  | 71 => 146
  | 73 => 153
  | 79 => 166
  | 83 => 175
  | 89 => 186
  | 97 => 202
  | 101 => 211
  | 103 => 218
  | 107 => 227
  | 109 => 234
  | 113 => 241
  | 127 => 270
  | 131 => 279
  | 137 => 292
  | 139 => 299
  | 149 => 318
  | 151 => 325
  | 157 => 333
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked_entries : verify 3 [2,1] seedPool 6 entries := by decide +kernel

private def terms := [1,2,3] ++ entries

private theorem terms_match {i : ℕ} (hi : i ≤ 333) : a i = terms.getD (i-1) 0 := by
  have allTerms := verify_sound (k := 0) (xs := entries) (v := 3) (tail := [2,1])
    rfl seed_valid checked_entries
  rw [show 0 + entries.length = 333 by decide +kernel] at allTerms
  have hprefix := prefix_L hi
  rw [allTerms] at hprefix
  simp only [List.reverse_append, List.reverse_reverse] at hprefix
  change (L i).reverse <+: terms at hprefix
  have hlen : i-1 < (L i).reverse.length := by rw [List.length_reverse, length_L]; omega
  rw [a, List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ (hlen.trans_le hprefix.length_le)]
  exact hprefix.getElem hlen

private def listed : Finset ℕ := {5,13,17,29,41,43,47,59,67,97,157}

private def value (i : ℕ) := terms.getD (i-1) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem first_facts : ∀ j : Fin 158, j.val.Prime → 3 < j.val →
    let n := firstIndex j.val
    1 < n ∧ n ≤ 333 ∧ j.val ∣ value n ∧
    ((terms.take (n-1)).all (fun y => !decide (j.val ∣ y)) = true) ∧
    (value n = 3*j.val ↔ j.val ∈ listed) := by decide +kernel

private theorem listed_prime : ∀ j : Fin 158, j.val ∈ listed → j.val.Prime ∧ 3 < j.val := by
  decide +kernel

def ByThree (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n, 1 ≤ n ∧ a n = 3*p ∧ ∀ m, 1 ≤ m → m < n → ¬p ∣ a m

theorem small (p : ℕ) (hp : p ≤ 157) : ByThree p ↔ p ∈ listed := by
  let j : Fin 158 := ⟨p, by omega⟩
  have classify (hp' : p.Prime) (hp3 : 3 < p) :
      ∃ n, 0 < n ∧ p ∣ a n ∧ (∀ i, 0 < i → i < n → ¬ p ∣ a i) ∧
        (a n = 3*p ↔ p ∈ listed) := by
    obtain ⟨hn, hb, hd, hf, hc⟩ := first_facts j hp' hp3
    let n := firstIndex p
    change 1 < n at hn
    change n ≤ 333 at hb
    refine ⟨n, by omega, ?_, ?_, ?_⟩
    · rw [terms_match hb]
      exact hd
    · intro i hi hin
      rw [terms_match (by omega : i ≤ 333)]
      have hlen : terms.length = 336 := by decide +kernel
      have ht : i-1 < (terms.take (n-1)).length := by
        rw [List.length_take, hlen]
        omega
      have hm := List.getElem_mem (l := terms.take (n-1)) (n := i-1) ht
      rw [List.getElem_take] at hm
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using List.all_eq_true.mp hf _ hm
    · rw [terms_match hb]
      exact hc
  constructor
  · rintro ⟨hp',k,hk,he,hf⟩
    have hd : p ∣ a k := he ▸ dvd_mul_left p 3
    have hp3 : 3 < p := by
      by_contra! h
      have hseed (i : ℕ) (hi : 0 < i) (hu : i ≤ 3) : a i = i :=
        (Greedy373.list_model_eq hi).trans (Greedy373.seed hu)
      have heq : k ≤ p := le_of_not_gt fun e ↦ hf p hp'.pos e (by rw [hseed p hp'.pos h])
      rw [hseed k hk (by omega)] at he
      have := hp'.pos
      omega
    obtain ⟨n, hn, hd', hf', hc'⟩ := classify hp' hp3
    have heq : k = n := by
      rcases lt_trichotomy k n with h | h | h
      · exact False.elim (hf' k hk h hd)
      · exact h
      · exact False.elim (hf n hn h hd')
    exact hc'.mp (by rwa [← heq])
  · intro hl
    obtain ⟨hp', hp3⟩ := listed_prime j hl
    obtain ⟨n, hn, hd, hf, hc⟩ := classify hp' hp3
    exact ⟨hp', n, hn, hc.mpr hl, hf⟩

end Intro372

namespace Greedy373

theorem large_prime (hg : AllGood) {p : ℕ} (hp : 157 < p) : ¬Intro372.ByThree p := by
  rintro ⟨hpr,n,hn,he,hf⟩
  have hev : a n = 3*p := (list_model_eq hn).symm.trans he
  have hf' (i : ℕ) (hi : 0 < i) (hin : i < n) : ¬p ∣ a i :=
    (list_model_eq hi) ▸ hf i hi hin
  have hn3 : 3 < n := index_gt_three (by omega : 3 < p) hn (by rw [hev]; exact dvd_mul_left _ _)
  have h2p (m : ℕ) (hm : 3 < m) (hmu : m ≤ n) (h2 : ¬2 ∣ a (m-1)) : a m ≤ 2*p := by
    have hpos : 0 < 2*p := by omega
    apply minimal hm
    refine ⟨hpos,?_,(Nat.prime_two.coprime_iff_not_dvd.mpr h2).mul_left
      (hpr.coprime_iff_not_dvd.mpr (hf' _ (by omega) (by omega))),2,by decide,by omega,?_⟩
    · intro i hi him h
      exact hf' i hi (by omega) (h ▸ dvd_mul_left p 2)
    · exact gcd_gt Nat.prime_two hpos (dvd_mul_right _ _) (by rw [seed (by decide : 2 ≤ 3)])
  have h2 : 2 ∣ a (n-1) := by
    by_contra h
    have := h2p n hn3 le_rfl h
    omega
  have hk : 3 < n-1 := by
    by_contra! h
    rw [seed h] at h2
    omega
  have h3 : ¬ 3 ∣ a (n-1) := by
    refine not_prev_dvd Nat.prime_three (by omega) ?_
    rw [Nat.sub_add_cancel hn,hev]
    exact dvd_mul_right _ _
  have hm : 1 < a (n-1) := bigger (by omega)
  have hn2 : a (n-1) ≠ 2 := fun e ↦ (show n-1 ≠ 2 by omega)
    (injective (e.trans (seed (by decide : 2 ≤ 3)).symm))
  have hc : Cmp (a (n-1)) :=
    ⟨hm,fun h ↦ hn2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp h2).symm⟩
  have hu := h2p (n-1) hk (by omega) (not_prev_dvd Nat.prime_two (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n-1)]))
  have hb := (hg (n-1) (by omega) hc).2.2.1 h2 h3
  rw [Nat.sub_add_cancel hn,hev] at hb
  omega

theorem solved (hf : FiniteClaim) :
    {p : ℕ | p.Prime ∧ ∃ n, 1 ≤ n ∧ OMA.S_oeis_a372078.a n = 3 * p ∧
      ∀ m, 1 ≤ m → m < n → ¬ p ∣ OMA.S_oeis_a372078.a m} =
    ((({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ)) : Set ℕ) := by
  ext p
  change Intro372.ByThree p ↔ p ∈ ({5,13,17,29,41,43,47,59,67,97,157} : Finset ℕ)
  rcases le_or_gt p 157 with h|h
  · exact Intro372.small p h
  · exact iff_of_false (large_prime (all_good hf) h) (by simp; omega)

end Greedy373

/-! ## Verified finite replay and accelerated transitions -/

namespace Greedy373

def Old (n v : ℕ) : Prop := ∃ j, 0 < j ∧ j ≤ n ∧ a j = v
def Seen (n v : ℕ) : Prop := ∃ j, 0 < j ∧ j ≤ n ∧ 1 < v.gcd (a j)
def Past (n : ℕ) : Prop := ∀ i, 0 < i → i < n → Cmp (a i) → Good (a i) (a (i+1))
def Done (d : ℕ) : Prop := ∀ m, 10 < m → m < d → ¬Nat.Prime m → Covered m

theorem old_step {n t v : ℕ} (h : a (n+1) = v) : Old (n+1) t ↔ Old n t ∨ t = v := by
  constructor
  · rintro ⟨i,hi,he,ht⟩
    rcases he.eq_or_lt with he|he
    · subst i; exact .inr (ht.symm.trans h)
    · exact .inl ⟨i,hi,by omega,ht⟩
  · rintro (⟨i,hi,he,ht⟩|he)
    · exact ⟨i,hi,by omega,ht⟩
    · exact ⟨n+1,by omega,le_rfl,h.trans he.symm⟩

theorem seen_step {n t v : ℕ} (h : a (n+1) = v) :
    Seen (n+1) t ↔ Seen n t ∨ 1 < t.gcd v := by
  constructor
  · rintro ⟨i,hi,he,ht⟩
    rcases he.eq_or_lt with he|he
    · subst i; exact .inr (by rwa [h] at ht)
    · exact .inl ⟨i,hi,by omega,ht⟩
  · rintro (⟨i,hi,he,ht⟩|he)
    · exact ⟨i,hi,by omega,ht⟩
    · exact ⟨n+1,by omega,le_rfl,by rwa [h]⟩

theorem past_step {n : ℕ} (h : Past n) (hg : Cmp (a n) → Good (a n) (a (n+1))) :
    Past (n+1) := by
  intro i hi hj
  rcases (show i ≤ n by omega).eq_or_lt with e|e
  · subst i; exact hg
  · exact h i hi e

theorem cover_step {n v c c' : ℕ} (h : Done c) (hv : a (n+1) = v) (hp : v.Prime)
    (hc : v < c) (hu : ∀ z, c ≤ z → z < c' → Cmp z → Old n z) :
    Done c' := by
  intro z hz ht hn
  rcases lt_or_ge z c with h₀|h₀
  · exact h z hz h₀ hn
  obtain ⟨i,hi,he,hz'⟩ := hu z h₀ ht ⟨by omega, hn⟩
  refine ⟨v,hp,by omega,?_⟩
  rw [index_val hi hz', index_val (Nat.succ_pos n) hv]
  omega

theorem seen_iff {n v : ℕ} (hv : 0 < v) :
    Seen n v ↔ ∃ p, p.Prime ∧ p ∣ v ∧ ∃ i, 0 < i ∧ i ≤ n ∧ p ∣ a i := by
  constructor
  · rintro ⟨i,hi,he,hg⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
    have ht := Nat.dvd_gcd_iff.mp hd
    exact ⟨p,hp,ht.1,i,hi,he,ht.2⟩
  · rintro ⟨p,hp,hd,i,hi,he,ht⟩
    exact ⟨i,hi,he,gcd_gt hp hv hd ht⟩

theorem seen_prime {n p : ℕ} (hp : p.Prime) :
    Seen n p ↔ ∃ i, 0 < i ∧ i ≤ n ∧ p ∣ a i := by
  rw [seen_iff hp.pos]
  constructor
  · rintro ⟨q,hq,hd,ht⟩
    rwa [← (Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
  · exact fun h ↦ ⟨p,hp,dvd_rfl,h⟩

theorem seen_of_factor {n v p : ℕ} (hv : 0 < v) (hp : Nat.Prime p) (hd : p ∣ v)
    (ho : Old n p) : Seen n v := by
  obtain ⟨i,hi,he,ht⟩ := ho
  exact (seen_iff hv).mpr ⟨p,hp,hd,i,hi,he,by rw [ht]⟩

theorem greedy_step {n v : ℕ} (hn : 3 ≤ n) (hv : 0 < v) (hnew : ¬Old n v)
    (hc : v.Coprime (a n)) (hs : Seen n v)
    (hmin : ∀ t, 0 < t → t < v → ¬Old n t → t.Coprime (a n) → Seen n t → False) :
    a (n+1) = v := by
  have hu : a (n+1) ≤ v := by
    by_contra! h
    obtain ⟨i,hi,hj,he⟩ := capture (by omega : 3 < n+1) hv h.le (by simpa using hc)
      (by obtain ⟨j,h₁,h₂,h₃⟩ := hs; exact ⟨j,h₁,by omega,h₃⟩)
    have hne : i ≠ n+1 := by rintro rfl; omega
    exact hnew ⟨i,hi,by omega,he⟩
  refine le_antisymm hu (le_of_not_gt ?_)
  intro h
  obtain ⟨h₁,h₂,h₃,i,hi,hj,he⟩ := selected (by omega : 3 < n+1)
  exact hmin _ h₁ h (fun ⟨j,hj,he,ht⟩ ↦ h₂ j hj (by omega) ht)
    (by simpa using h₃) ⟨i,hi,by omega,he⟩

theorem test_fact {k v : ℕ} (hk : k < v) (hv : v ≤ k^2) (hv1 : 1 < v) :
    (Nat.gcd (Nat.factorial k) v = 1) ↔ Nat.Prime v := by
  rw [Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    by_contra he
    rw [Nat.coprime_factorial_iff (by omega)] at h
    exact (Nat.minFac_sq_le_self (by omega) he).not_gt
      (hv.trans_lt (Nat.pow_lt_pow_left h (by decide)))
  · exact fun h ↦ h.coprime_factorial_of_lt hk

def testPrime (v : ℕ) := Nat.gcd (if v ≤ 1940 then Nat.factorial 256 else Nat.factorial 1940) v == 1

theorem test_prime {v : ℕ} (hl : 256 < v) (hu : v < 3763600) :
    testPrime v = true ↔ v.Prime := by
  unfold testPrime
  rw [beq_iff_eq]
  split
  · exact test_fact hl (by norm_num; omega) (by omega)
  · exact test_fact (by omega) (by norm_num; omega) (by omega)

theorem test_comp {v : ℕ} (hl : 256 < v) (hu : v < 3763600) :
    (!testPrime v) = true ↔ Cmp v := by
  simp [Cmp, ← test_prime hl hu, show 1 < v by omega]

end Greedy373

namespace Greedy373

def seek (test : ℕ → Bool) (v m : ℕ) : ℕ → ℕ
  | 0 => 64
  | n+1 => if m%2 == 0 && test v then 0 else seek test (v+2) (m >>> 1) n + 1

def taken (v m x : ℕ) : Prop := x < v ∨ m.testBit ((x-v)/2) = true

theorem seek_spec (test : ℕ → Bool) (v m n : ℕ) (h : seek test v m n < 64) :
    let j := seek test v m n
    m.testBit j = false ∧ test (v+2*j) = true ∧
      ∀ d < j, test (v+2*d) = true → m.testBit d = true := by
  induction n generalizing v m with
  | zero => simp [seek] at h
  | succ n ih =>
    simp only [seek] at h ⊢
    split_ifs at * with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc.1,hc.2]
    · obtain ⟨he,ht,hu⟩ := ih (v+2) (m >>> 1) (by omega)
      rw [Nat.testBit_shiftRight, add_comm 1] at he
      refine ⟨he,?_,?_⟩
      · convert ht using 2
        omega
      · intro d hd hg
        rcases d with _|d
        · simp only [mul_zero,add_zero] at hg
          have : m%2 ≠ 0 := fun h0 ↦ hc (by simp [hg,h0])
          exact Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
        · have hw := hu d (by omega) (by convert hg using 2; omega)
          rwa [Nat.testBit_shiftRight, add_comm 1] at hw

theorem seek_hit {test : ℕ → Bool} {v m n j : ℕ} (he : j = seek test v m n)
    (h : j < 64) : ¬taken v m (v+2*j) ∧ test (v+2*j) = true := by
  subst j
  obtain ⟨hu,ht,_⟩ := seek_spec test v m n h
  exact ⟨by simp [taken,hu],ht⟩

theorem seek_least {test : ℕ → Bool} {v m n j x : ℕ} (he : j = seek test v m n)
    (h : j < 64) (hp : x%2 = v%2) (hl : x < v+2*j) (ht : test x = true) :
    taken v m x := by
  by_cases hx : x < v
  · exact Or.inl hx
  subst j
  have he : v + 2*((x-v)/2) = x := by omega
  exact Or.inr ((seek_spec test v m n h).2.2 _ (by omega) (he.symm ▸ ht))

theorem mark {v x : ℕ} (m j : ℕ) (hp : x%2 = v%2) :
    taken v (m ||| 2^j) x ↔ taken v m x ∨ x = v+2*j := by
  simp only [taken, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : x < v
  · simp [h]
  · have he : j = (x-v)/2 ↔ x = v+2*j := by omega
    tauto

theorem advance {test : ℕ → Bool} {v m n j x : ℕ} (he : j = seek test v m n)
    (h : j < 64) (hp : x%2 = v%2) (ht : x < v+2*j → test x = true) :
    taken (v+2*j) (m >>> j) x ↔ taken v m x := by
  by_cases hx : x < v+2*j
  · exact iff_of_true (Or.inl hx) (seek_least he h hp hx (ht hx))
  · unfold taken
    rw [Nat.testBit_shiftRight,show j + (x-(v+2*j))/2 = (x-v)/2 by omega]
    simp [hx,show ¬x<v by omega]

end Greedy373

namespace Greedy373

def tinyPrime (v : ℕ) : Bool :=
  if v ≤ 32 then decide v.Prime else Nat.gcd (Nat.factorial 32) v == 1

theorem tiny_correct {v : ℕ} (h : v ≤ 1024) : tinyPrime v = true ↔ v.Prime := by
  unfold tinyPrime
  split
  · simp
  · rw [beq_iff_eq]
    exact test_fact (by omega) h (by omega)

def validJump (x y : ℕ) : Bool :=
  decide (y < 4*x ∧ (¬ 2 ∣ x → 100*y < 103*x) ∧
    (2 ∣ x → ¬ 3 ∣ x → 2*y < 3*x ∨ y ≤ 471) ∧ (100*y < 183*x ∨ y ≤ 471))

theorem validJump_sound {x y : ℕ} (h : validJump x y = true) : Good x y := by
  unfold Good
  exact of_decide_eq_true h

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

theorem scan_sound {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) : ∀ m < n, f m = true := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    intro m hm
    rcases (show m ≤ n by omega).eq_or_lt with rfl | he
    · exact h.1
    · exact ih h.2 m he

structure Slow where
  last : ℕ
  used : ℕ
  prod : ℕ
  cap : ℕ
  ok : Bool

def marked (m x : ℕ) : Bool := (m >>> x)%2 == 1

theorem marked_bit (m x : ℕ) : marked m x = true ↔ m.testBit x = true := by
  rw [marked,beq_iff_eq, Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_shiftRight, add_zero]

def Slow.legal (s : Slow) (v : ℕ) : Bool :=
  !marked s.used v && Nat.gcd v s.last == 1 && !(Nat.gcd v s.prod == 1)

def Slow.tick (s : Slow) (v c : ℕ) : Slow :=
  let ok := s.ok && 0 < v && v ≤ 1024 && s.legal v &&
    scan (fun z ↦ !(s.legal z)) v && (tinyPrime s.last || validJump s.last v) &&
    (c == s.cap || (tinyPrime v && v < s.cap && c ≤ 1024 &&
      scan (fun z ↦ z < s.cap || marked s.used z || tinyPrime z) c))
  ⟨v, s.used ||| 2^v, s.prod * v, c, ok⟩

structure SlowOK (s : Slow) (n : ℕ) : Prop where
  hn : 3 ≤ n
  prev : a n = s.last
  size : ∀ i, 0 < i → i ≤ n → a i ≤ 1024
  past : Past n
  done : Done s.cap
  marked : ∀ z, 0 < z → (s.used.testBit z = true ↔ Old n z)
  product : ∀ z, 0 < z → (¬Nat.Coprime z s.prod ↔ Seen n z)

theorem SlowOK.legal {s : Slow} {n v : ℕ} (h : SlowOK s n) (hv : 0 < v) :
    s.legal v = true ↔ ¬Old n v ∧ v.Coprime (a n) ∧ Seen n v := by
  simp only [Slow.legal,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq, h.prev, ← and_assoc,
    ← h.product _ hv, ← h.marked _ hv, ← marked_bit, Nat.Coprime]
  simp

theorem SlowOK.tick {s : Slow} {n v c : ℕ} (h : SlowOK s n)
    (ok : (s.tick v c).ok = true) : SlowOK (s.tick v c) (n+1) := by
  simp only [Slow.tick,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,hv⟩,hmax⟩,hleg⟩,hmin⟩,hj⟩,hc⟩ := ok
  obtain ⟨hnew,hco,hseen⟩ := (h.legal hv).mp hleg
  have he : a (n+1) = v := by
    apply greedy_step h.hn hv hnew hco hseen
    intro t ht hl h₁ h₂ h₃
    have g := scan_sound hmin t hl
    have hh := (h.legal ht).mpr ⟨h₁,h₂,h₃⟩
    simp [hh] at g
  refine ⟨by have := h.hn; omega,he,?_,?_,?_,?_,?_⟩
  · intro i hi hil
    rcases hil.eq_or_lt with h'|h'
    · subst i; rwa [he]
    · exact h.size i hi (by omega)
  · apply past_step h.past
    intro hcmp
    have ht := h.size n (by have := h.hn; omega) le_rfl
    rw [he,h.prev]
    rcases hj with hh|hh
    · rw [h.prev] at ht hcmp
      exact False.elim (hcmp.2 ((tiny_correct ht).mp hh))
    · exact validJump_sound hh
  · change Done c
    rcases hc with h'|⟨⟨⟨hp,hlt⟩,hu⟩,hcap⟩
    · rw [h']; exact h.done
    · apply cover_step h.done he ((tiny_correct hmax).mp hp) hlt
      intro z hz hzc hcmp
      have he' := scan_sound hcap z hzc
      simp only [Bool.or_eq_true,decide_eq_true_eq,marked_bit,
        tiny_correct (show z ≤ 1024 by omega)] at he'
      exact (h.marked _ (by have := hcmp.1; omega)).mp
        ((he'.resolve_right hcmp.2).resolve_left (not_lt.mpr hz))
  · intro z hz
    simp only [Slow.tick,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,h.marked z hz,old_step he,eq_comm (a:=v)]
  · intro z hz
    have hp : 0 < z.gcd v := Nat.gcd_pos_of_pos_left _ hz
    change ¬z.Coprime (s.prod * v) ↔ Seen (n+1) z
    rw [Nat.coprime_mul_iff_right, not_and_or, seen_step he, ← h.product z hz]
    exact or_congr_right (by unfold Nat.Coprime; omega)

def Slow.replay : ℕ → ℕ → Slow → Slow
  | 0, _, s => s
  | n+1, w, s => Slow.replay n (w >>> 20) (s.tick (w%1024) ((w >>> 10)%1024))

theorem Slow.replay_ok {l w : ℕ} {s : Slow} (h : (Slow.replay l w s).ok = true) :
    s.ok = true ∧ ∀ n, SlowOK s n → SlowOK (Slow.replay l w s) (n+l) := by
  induction l generalizing w s with
  | zero => exact ⟨h, fun _ g ↦ g⟩
  | succ l ih =>
    rw [Slow.replay] at h ⊢
    obtain ⟨g,t⟩ := ih h
    refine ⟨?_,fun n hn ↦ ?_⟩
    · simp only [Slow.tick,Bool.and_eq_true] at g
      exact g.1.1.1.1.1.1
    · rw [show n+(l+1)=n+1+l by omega]
      exact t (n+1) (hn.tick g)

def Slow.matching (s t : Slow) : Bool :=
  s.ok && s.last == t.last && s.used == t.used && s.prod == t.prod && s.cap == t.cap && t.ok

theorem Slow.batch {s : Slow} {n : ℕ} (h : SlowOK s n) (l w : ℕ) (t : Slow)
    (hc : (Slow.replay l w s).matching t = true) : SlowOK t (n+l) := by
  simp only [Slow.matching,Bool.and_eq_true,beq_iff_eq] at hc
  have he : Slow.replay l w s = t := by
    generalize Slow.replay l w s = u at hc ⊢
    cases u
    cases t
    simp only [Slow.mk.injEq] at *
    grind
  rw [← he]
  exact (Slow.replay_ok hc.1.1.1.1.1).2 n h

def start3 : Slow := ⟨3,15,6,11,true⟩

theorem slow3 : SlowOK start3 3 := by
  refine ⟨le_rfl,seed le_rfl,?_,?_,?_,?_,?_⟩
  · intro i hi hu
    rw [seed hu]; omega
  · intro i hi hu hc
    rw [seed (by omega : i ≤ 3)] at hc
    have h1 := hc.1
    exact False.elim (hc.2 (by rw [show i=2 by omega]; decide))
  · intro m hm hu
    change m < 11 at hu
    omega
  · intro z hz
    change (15:ℕ).testBit z = true ↔ Old 3 z
    by_cases h : z ≤ 3
    · exact iff_of_true (by interval_cases z <;> decide) ⟨z,hz,h,seed h⟩
    have hu : 15 < 2^z := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ z by omega); omega
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt hu]
    simp only [Nat.zero_mod, Nat.zero_ne_one,decide_false,Bool.false_eq_true,false_iff]
    rintro ⟨i,hi,he,hz'⟩
    rw [seed he] at hz'
    omega
  · intro z hz
    change ¬z.Coprime (2*3) ↔ Seen 3 z
    rw [Nat.coprime_mul_iff_right, not_and_or]
    unfold Nat.Coprime
    have h2 := Nat.gcd_pos_of_pos_left 2 hz
    have h3 := Nat.gcd_pos_of_pos_left 3 hz
    constructor
    · rintro (h|h)
      · exact ⟨2,by decide,by decide,by rw [seed (by decide : 2 ≤ 3)]; omega⟩
      · exact ⟨3,by decide,by decide,by rw [seed le_rfl]; omega⟩
    · rintro ⟨i,hi,he,ht⟩
      rw [seed he] at ht
      interval_cases i
      · simp at ht
      · exact .inl ht.ne'
      · exact .inr ht.ne'

end Greedy373

namespace Greedy373

structure State where
  prev : ℕ
  E : ℕ
  F : ℕ
  O : ℕ
  G : ℕ
  cap : ℕ
  pr : Bool
  ok : Bool

def State.tag (s : State) (e o E F O G : ℕ) : State :=
  let p := e/2
  let b := testPrime p
  let ok := s.ok && e < s.O && e < 2*s.E && 2*o < 3*s.E && 2*o < 3*e &&
    (s.pr || 100*e < 103*s.prev) && o < 3763600 && O < 3763600 && (!b || p < s.cap)
  ⟨if b then p else o,E,F,O,G,if b then min E O else s.cap,b,ok⟩

def State.jump (s : State) (j u k v : ℕ) : State :=
  let e := s.E+2*j
  let o := s.O+2*k
  let E := s.E+2*u
  let F := (s.F ||| 2^j) >>> u
  let O := s.O+2*v
  let G := (s.G ||| 2^k) >>> v
  if j < 64 && u < 64 && k < 64 && v < 64 then s.tag e o E F O G
  else ⟨0,0,0,0,0,0,false,false⟩

def State.step (s : State) : State :=
  let j := seek (fun x ↦ Nat.gcd x s.prev == 1) s.E s.F 24
  let e := s.E+2*j
  let u := seek (fun _ ↦ true) s.E (s.F ||| 2^j) 16
  let k := seek (fun x ↦ !testPrime x && Nat.gcd x e == 1) s.O s.G 24
  let v := seek (fun x ↦ !testPrime x) s.O (s.G ||| 2^k) 16
  s.jump j u k v

def State.batch : ℕ → State → State
  | 0, s => s.step
  | n+1, s => State.batch n (State.batch n s)

structure Stable (s : State) (n : ℕ) : Prop where
  hn : 3 ≤ n
  last : a n = s.prev
  hpr : s.pr = true → (a n).Prime
  past : Past n
  done : Done s.cap
  e0 : 514 ≤ s.E
  o0 : 256 < s.O
  pe : s.E%2 = 0
  po : s.O%2 = 1
  even : ∀ z, 2 < z → z%2 = 0 → (Old n z ↔ taken s.E s.F z)
  odd : ∀ z, Cmp z → z%2 = 1 → (Old n z ↔ taken s.O s.G z)
  awake : ∀ p, Nat.Prime p → Seen n p → Old n p
  twice : ∀ p, Nat.Prime p → Old n p → Old n (2*p)

def Reached (s : State) := ∃ n, Stable s n

theorem even_composite {z : ℕ} (h : 2 < z) (he : z%2 = 0) : Cmp z := by
  refine ⟨by omega,fun hp ↦ ?_⟩
  exact h.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by omega))

theorem old_small {s : State} {n p : ℕ} (h : Stable s n) (hp : Nat.Prime p)
    (he : 2*p < s.E) : Old n p := by
  have hh := hp.two_le
  have ho : Old n (2*p) := (h.even _ (by omega) (by omega)).mpr (Or.inl he)
  obtain ⟨i,hi,hin,he⟩ := ho
  exact h.awake p hp ((seen_prime hp).mpr ⟨i,hi,hin,by rw [he]; exact dvd_mul_left _ _⟩)

theorem factor_small {s : State} {n o p : ℕ} (h : Stable s n)
    (ho : Cmp o) (hodd : o%2=1) (hb : 2*o < 3*s.E) (hp : p.Prime) (hd : p ∣ o) : Old n p := by
  obtain ⟨v,hv⟩ := hd
  have ho1 := ho.1
  have hone : v ≠ 1 := by
    intro he
    rw [he,mul_one] at hv
    exact ho.2 (hv.symm ▸ hp)
  have hv2 : v ≠ 2 := by intro he; rw [he] at hv; omega
  have hv0 : v ≠ 0 := by intro he; rw [he,mul_zero] at hv; omega
  have hh := Nat.mul_le_mul_left p (show 3 ≤ v by omega)
  exact old_small h hp (by omega)

theorem even_pick {s : State} {n j : ℕ} (h : Stable s n)
    (he : j = seek (fun x ↦ Nat.gcd x s.prev == 1) s.E s.F 24) (hj : j < 64)
    (hlo : s.E+2*j < s.O) :
    a (n+1) = s.E+2*j ∧ ¬ Old n (s.E+2*j) := by
  obtain ⟨hn,ht⟩ := seek_hit he hj
  have hs := h.e0
  have hp := h.pe
  have hnew : ¬ Old n (s.E+2*j) := fun ho ↦ hn ((h.even _ (by omega) (by omega)).mp ho)
  have hc : (s.E+2*j).Coprime (a n) := by rw [h.last]; exact beq_iff_eq.mp ht
  have ho := old_small h Nat.prime_two (by omega)
  refine ⟨greedy_step h.hn (by omega) hnew hc
    (seen_of_factor (by omega) Nat.prime_two (by omega) ho) ?_,hnew⟩
  intro t ht hlt hu hc hseen
  by_cases hpr : Nat.Prime t
  · exact hu (h.awake t hpr hseen)
  have h1 : 1 < t := by
    by_contra! hg
    obtain ⟨i,hi,he,hgcd⟩ := hseen
    rw [show t = 1 by omega] at hgcd
    simp at hgcd
  by_cases hev : t%2=0
  · have h2 : 2 < t := by
      have ne : t ≠ 2 := fun e ↦ hpr (e.symm ▸ Nat.prime_two)
      omega
    apply hu
    apply (h.even t h2 hev).mpr
    refine seek_least he hj (by omega) hlt ?_
    rw [h.last] at hc
    exact beq_iff_eq.mpr hc
  · exact hu ((h.odd t ⟨h1,hpr⟩ (by omega)).mpr (Or.inl (by omega)))

theorem odd_pick {s : State} {n k e : ℕ} (h : Stable s n) (he : a (n+1) = e) (hev : e%2=0)
    (ho : k = seek (fun x ↦ !testPrime x && Nat.gcd x e == 1) s.O s.G 24) (hk : k < 64)
    (hb : 2*(s.O+2*k) < 3*s.E) (hu : s.O+2*k < 3763600) :
    a (n+2) = s.O+2*k ∧ Cmp (s.O+2*k) := by
  obtain ⟨hn,ht⟩ := seek_hit ho hk
  have h0 := h.o0
  have hp := h.po
  rw [Bool.and_eq_true] at ht
  obtain ⟨hq,hg⟩ := ht
  have hoc := (test_comp (by omega) hu).mp hq
  have hodd : (s.O+2*k)%2=1 := by omega
  have hnew : ¬Old (n+1) (s.O+2*k) := by
    rw [old_step he]
    exact not_or.mpr ⟨fun hm ↦ hn ((h.odd _ hoc hodd).mp hm),by omega⟩
  have hc : (s.O+2*k).Coprime (a (n+1)) := by rw [he]; exact beq_iff_eq.mp hg
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd hoc.1.ne'
  have hpr := factor_small h hoc hodd hb hp' hd
  have hs : Seen (n+1) (s.O+2*k) :=
    (seen_step he).mpr (Or.inl (seen_of_factor (by omega) hp' hd hpr))
  refine ⟨greedy_step (by have := h.hn; omega) (by omega) hnew hc hs ?_, hoc⟩
  intro t ht hl ht' hc hseen
  rw [he] at hc
  rw [old_step he] at ht'
  have hseen' := (seen_step he).mp hseen
  have hn' : Seen n t := hseen'.resolve_right (by rw [show t.gcd e = 1 from hc]; simp)
  by_cases hpr' : Nat.Prime t
  · exact ht' (Or.inl (h.awake t hpr' hn'))
  have h1 : 1 < t := by
    by_contra! hg
    obtain ⟨i,hi,he,hgcd⟩ := hn'
    rw [show t = 1 by omega] at hgcd
    simp at hgcd
  have h2 : t%2=1 := by
    by_contra heven
    have := gcd_gt Nat.prime_two ht (by omega) (show 2 ∣ e by omega)
    exact this.ne' hc
  apply ht'
  left
  apply (h.odd t ⟨h1,hpr'⟩ h2).mpr
  by_cases hlt : t < s.O
  · exact Or.inl hlt
  · refine seek_least ho hk (by omega) hl ?_
    rw [Bool.and_eq_true]
    exact ⟨(test_comp (by omega) (by omega)).mpr ⟨h1,hpr'⟩, beq_iff_eq.mpr hc⟩

end Greedy373

namespace Greedy373

def start : State := ⟨777,532,0,781,0,522,false,true⟩

def Slow.matches (s : Slow) (v : ℕ) : Bool :=
  if tinyPrime v then
    (Nat.gcd v s.prod == 1 || marked s.used v) && (!marked s.used v || marked s.used (2*v))
  else if v ≤ 1 then true else
    marked s.used v == (if v%2=0 then decide (v<532) else decide (v<781))

theorem slow_bound {s : Slow} {n z : ℕ} (h : SlowOK s n) (hz : Old n z) : z ≤ 1024 := by
  obtain ⟨i,hi,he,hz⟩ := hz
  exact hz ▸ h.size i hi he

theorem start_ok {s : Slow} (h : SlowOK s 574) (hp : s.last = 777) (hc : s.cap = 522)
    (ok : scan s.matches 1025 = true) : Reached start := by
  have ho (z : ℕ) (hz : Cmp z) :
      Old 574 z ↔ (if z%2=0 then z<532 else z<781) := by
    have h1 := hz.1
    have h0 : 0 < z := by omega
    by_cases hu : z ≤ 1024
    · have hh := scan_sound ok z (by omega)
      have ht : ¬tinyPrime z = true := fun he ↦ hz.2 ((tiny_correct hu).mp he)
      rw [Slow.matches, if_neg ht, if_neg (by omega), beq_iff_eq] at hh
      rw [← h.marked z h0, ← marked_bit, hh]
      split <;> simp
    · exact iff_of_false (fun he ↦ hu (slow_bound h he)) (by split <;> omega)
  have hprime (p) (ht : Nat.Prime p) (hu : p ≤ 1024) :
      (Seen 574 p → Old 574 p) ∧ (Old 574 p → Old 574 (2*p)) := by
    have hh := scan_sound ok p (by omega)
    rw [Slow.matches, if_pos ((tiny_correct hu).mpr ht)] at hh
    have ht0 := ht.pos
    rw [← h.marked p ht0, ← h.marked (2*p) (by omega),
      ← marked_bit, ← marked_bit, ← h.product p ht0, Nat.Coprime]
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at hh
    exact ⟨fun hs ↦ hh.1.resolve_left hs, fun he ↦ hh.2.resolve_left (by simp [he])⟩
  refine ⟨574,h.hn,h.prev.trans hp,by simp [start],h.past,
    (show Done 522 from hc ▸ h.done),by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · intro z hz he
    simpa [start,taken,he] using ho z (even_composite hz he)
  · intro z hz he
    simpa [start,taken,he] using ho z hz
  · intro p ht hs
    obtain ⟨i,hi,he,hd⟩ := (seen_prime ht).mp hs
    exact (hprime p ht ((Nat.le_of_dvd (pos hi) hd).trans (h.size i hi he))).1 hs
  · intro p ht ho
    exact (hprime p ht (slow_bound h ho)).2 ho

end Greedy373

namespace Greedy373

theorem active_pair {s : State} {n e o : ℕ} (h : Stable s n)
    (he : a (n+1) = e) (ho : a (n+2) = o)
    (hem : e%2=0) (he0 : 0 < e) (he2 : e < 2*s.E)
    (hoc : Cmp o) (hom : o%2=1) (ho2 : 2*o < 3*s.E)
    (p : ℕ) (hp : Nat.Prime p) (hs : Seen (n+2) p) : Old n p ∨ p=e/2 := by
  obtain ⟨i,hi,hil,hd⟩ := (seen_prime hp).mp hs
  rcases le_or_gt i n with hu | hu
  · exact .inl (h.awake p hp ((seen_prime hp).mpr ⟨i,hi,hu,hd⟩))
  by_cases hv : i = n+2
  · rw [hv,ho] at hd
    exact .inl (factor_small h hoc hom ho2 hp hd)
  rw [show i=n+1 by omega,he] at hd
  by_cases hb : p=2
  · exact .inl (old_small h hp (by have := h.e0; omega))
  have hd' : p ∣ 2*(e/2) := by rwa [show 2*(e/2)=e by omega]
  have hd'' : p ∣ e/2 := (hp.dvd_mul.mp hd').resolve_left
    (fun h ↦ hb ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  by_cases hh : p=e/2
  · exact Or.inr hh
  obtain ⟨v,hv⟩ := hd''
  have hv2 : 2 ≤ v := by
    by_contra! ht
    interval_cases v <;> simp at hv <;> omega
  have hm := Nat.mul_le_mul_left p hv2
  exact .inl (old_small h hp (by omega))

theorem prime_still {n e o p : ℕ} (he : a (n+1)=e) (ho : a (n+2)=o)
    (hc : Cmp e) (hc' : Cmp o) (hp : p.Prime) :
    Old (n+2) p ↔ Old n p := by
  have h₁ : p ≠ e := fun h ↦ hc.2 (h ▸ hp)
  have h₂ : p ≠ o := fun h ↦ hc'.2 (h ▸ hp)
  simp only [old_step ho,old_step he,h₁,h₂,or_false]

theorem after_pair_prime {n e o p : ℕ} (hn : 3 ≤ n)
    (he : a (n+1)=e) (ho : a (n+2)=o)
    (hp : p.Prime) (hep : 2*p=e)
    (hnew : ¬Old (n+2) p)
    (hsmall : ∀ z, z < p → Cmp z → Old (n+2) z)
    (hact : ∀ q, Nat.Prime q → Seen (n+2) q → Old n q ∨ q=p) :
    a (n+3) = p := by
  have hd : p ∣ a (n+1) := by rw [he,← hep]; exact dvd_mul_left _ _
  have hc : p.Coprime (a (n+2)) :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ not_prev_dvd hp (Nat.succ_pos n) h hd
  refine greedy_step (by omega : 3 ≤ n+2) hp.pos hnew hc
    ((seen_prime hp).mpr ⟨n+1,by omega,by omega,hd⟩) ?_
  intro z hz hz' hu _ hs
  by_cases hpr : Nat.Prime z
  · have hh := (hact z hpr hs).resolve_right hz'.ne
    exact hu ((old_step ho).mpr (.inl ((old_step he).mpr (.inl hh))))
  have ht : 1 < z := by
    by_contra! h
    obtain ⟨i,_,_,hg⟩ := hs
    rw [show z=1 by omega] at hg
    simp at hg
  exact hu (hsmall z hz' ⟨ht,hpr⟩)

theorem old_below {n E F O G : ℕ}
    (even : ∀ z, 2 < z → z%2=0 → (Old n z ↔ taken E F z))
    (odd : ∀ z, Cmp z → z%2=1 → (Old n z ↔ taken O G z))
    (z : ℕ) (hz : z < min E O) (hc : Cmp z) : Old n z := by
  by_cases h : z%2=0
  · have he := hc.1
    have hn : z ≠ 2 := fun e ↦ hc.2 (e.symm ▸ Nat.prime_two)
    exact (even z (by omega) h).mpr (Or.inl (by omega))
  · exact (odd z hc (by omega)).mpr (Or.inl (by omega))

theorem good_short {x y : ℕ} (h : 100*y < 103*x) : Good x y := by
  unfold Good
  omega

set_option maxHeartbeats 1000000 in
theorem settle {s : State} {n e o E F O G : ℕ} (h : Stable s n)
    (he : a (n+1) = e) (ho : a (n+2) = o)
    (hne : ¬Old n e) (hem : e%2=0) (hom : o%2=1) (hoc : Cmp o)
    (he0 : s.E ≤ e) (ho0 : s.O ≤ o) (hE : s.E ≤ E) (hO : s.O ≤ O)
    (hpe : E%2=0) (hpo : O%2=1)
    (even : ∀ z, 2 < z → z%2=0 → (Old (n+2) z ↔ taken E F z))
    (odd : ∀ z, Cmp z → z%2=1 → (Old (n+2) z ↔ taken O G z))
    (ok : (s.tag e o E F O G).ok = true) :
    Reached (s.tag e o E F O G) := by
  simp only [State.tag,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,hes⟩,he2⟩,ho2⟩,hjump⟩,hpast⟩,hoU⟩,_⟩,ht⟩ := ok
  have hs := h.e0
  have hso := h.o0
  have hec := even_composite (by omega) hem
  have hac := active_pair h he ho hem (by omega) he2 hoc hom ho2
  have h₁ : Past (n+1) := by
    apply past_step h.past
    intro hc
    rcases hpast with hpr|hpr
    · exact False.elim (hc.2 (h.hpr hpr))
    · rw [h.last,he]
      exact good_short hpr
  have h₂ : Past (n+2) := by
    apply past_step h₁
    intro _
    rw [he,ho]
    unfold Good
    omega
  let p := e/2
  have heq : 2*p=e := by unfold p; omega
  have hp0 : 256 < p := by omega
  have hpU : p < 3763600 := by omega
  have ht' := test_prime hp0 hpU
  have ht2 (q : ℕ) (hq : q.Prime) (hu : Old (n+2) q) : Old (n+2) (2*q) :=
    (old_step ho).mpr (.inl ((old_step he).mpr (.inl
      (h.twice q hq ((prime_still he ho hec hoc hq).mp hu)))))
  by_cases htest : testPrime p = true
  · have hpr := ht'.mp htest
    have hcap : p < s.cap := ht.resolve_left (by simp [p] at htest; simp [htest])
    have hlow := old_below even odd
    have hnew : ¬Old (n+2) p := fun hold ↦ hne (heq ▸
      h.twice p hpr ((prime_still he ho hec hoc hpr).mp hold))
    have h3 := after_pair_prime h.hn he ho hpr heq hnew (fun z hz ↦ hlow z (by omega)) hac
    have h4 : Past (n+3) := by
      apply past_step h₂
      intro _
      rw [ho,h3]
      exact good_short (by omega)
    have h5 := cover_step h.done h3 hpr hcap (fun z _ ↦ hlow z)
    have hpv : (s.tag e o E F O G).prev = p := if_pos htest
    have hcv : (s.tag e o E F O G).cap = min E O := if_pos htest
    refine ⟨n+3,by omega,h3.trans hpv.symm,fun _ ↦ h3.symm ▸ hpr,h4,
      (by rw [hcv]; exact h5),show 514 ≤ E by omega,show 256 < O by omega,hpe,hpo,?_,?_,?_,?_⟩
    · intro z hz hmod
      have hn : z ≠ p := fun h ↦ (even_composite hz hmod).2 (h.symm ▸ hpr)
      rw [old_step h3,or_iff_left hn]
      exact even z hz hmod
    · intro z hz hmod
      have hn : z ≠ p := fun h ↦ hz.2 (h.symm ▸ hpr)
      rw [old_step h3,or_iff_left hn]
      exact odd z hz hmod
    · intro q hq hseen
      rw [old_step h3]
      rcases (seen_step h3).mp hseen with hh|hh
      · rcases hac q hq hh with h|h
        · exact Or.inl ((old_step ho).mpr (.inl ((old_step he).mpr (.inl h))))
        · exact Or.inr h
      · have hd : q ∣ p := by
          by_contra hd
          exact hh.ne' (hq.coprime_iff_not_dvd.mpr hd)
        exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd)
    · intro q hq hq'
      rw [old_step h3]
      rcases (old_step h3).mp hq' with hh|hh
      · exact Or.inl (ht2 q hq hh)
      · subst q
        exact Or.inl ((old_step ho).mpr (.inl ((old_step he).mpr (Or.inr heq))))
  · have hnp : ¬p.Prime := mt ht'.mpr htest
    have hpv : (s.tag e o E F O G).prev = o := if_neg htest
    have hcv : (s.tag e o E F O G).cap = s.cap := if_neg htest
    refine ⟨n+2,by have := h.hn; omega,ho.trans hpv.symm,
      fun hp ↦ False.elim (htest hp),h₂,(by rw [hcv]; exact h.done),
      show 514 ≤ E by omega,show 256 < O by omega,hpe,hpo,even,odd,?_,ht2⟩
    intro q hq hseen
    have hu := (hac q hq hseen).resolve_right (fun h ↦ hnp ((congrArg Nat.Prime h).mp hq))
    exact (old_step ho).mpr (.inl ((old_step he).mpr (.inl hu)))

end Greedy373

namespace Greedy373

set_option maxHeartbeats 1000000 in
theorem jump_sound (s : State) (j u k v : ℕ)
    (hj : j = seek (fun x ↦ Nat.gcd x s.prev == 1) s.E s.F 24)
    (hu : u = seek (fun _ ↦ true) s.E (s.F ||| 2^j) 16)
    (hk : k = seek (fun x ↦ !testPrime x && Nat.gcd x (s.E+2*j) == 1) s.O s.G 24)
    (hv : v = seek (fun x ↦ !testPrime x) s.O (s.G ||| 2^k) 16)
    (ok : (s.jump j u k v).ok = true) :
    s.ok = true ∧ (Reached s → Reached (s.jump j u k v)) := by
  have hs : (j<64 && u<64 && k<64 && v<64) = true := by
    by_contra he
    simp [State.jump, he] at ok
  unfold State.jump at ok ⊢
  simp only [if_pos hs] at ok ⊢
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hj',hu'⟩,hk'⟩,hv'⟩ := hs
  have ht := ok
  simp only [State.tag, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc,hlo⟩,_⟩,hb⟩,_⟩,_⟩,hoU⟩,hOU⟩,_⟩ := ht
  refine ⟨hc,?_⟩
  rintro ⟨n,h⟩
  obtain ⟨he,hnew⟩ := even_pick h hj hj' hlo
  have hem : (s.E+2*j)%2=0 := by have := h.pe; omega
  have hom : (s.O+2*k)%2=1 := by have := h.po; omega
  obtain ⟨ho,hoc⟩ := odd_pick h he hem hk hk' hb hoU
  refine settle h he ho hnew hem hom hoc (by omega) (by omega) (by omega) (by omega)
    (by have := h.pe; omega) (by have := h.po; omega) ?_ ?_ ok
  · intro z hz hmod
    have hp := hmod.trans h.pe.symm
    have ht : z ≠ s.O + 2*k := by omega
    rw [old_step ho, old_step he, or_iff_left ht, h.even _ hz hmod]
    exact ((advance hu hu' hp (fun _ ↦ rfl)).trans (mark s.F j hp)).symm
  · intro z hz hmod
    have hp := hmod.trans h.po.symm
    have ht : z ≠ s.E + 2*j := by omega
    rw [old_step ho,old_step he,or_iff_left ht,h.odd _ hz hmod]
    by_cases hlt : z < s.O
    · exact iff_of_true (Or.inl (Or.inl hlt)) (Or.inl (by omega))
    exact ((advance hv hv' hp (fun hl ↦ (test_comp (by have := h.o0; omega)
      (by omega)).mpr hz)).trans (mark s.G k hp)).symm

theorem step_sound {s : State} (ok : s.step.ok = true) :
    s.ok = true ∧ (Reached s → Reached s.step) :=
  jump_sound s _ _ _ _ rfl rfl rfl rfl ok

theorem batch_sound {n : ℕ} {s : State} (ok : (State.batch n s).ok = true) :
    s.ok = true ∧ (Reached s → Reached (State.batch n s)) := by
  induction n generalizing s with
  | zero => exact step_sound ok
  | succ n ih =>
    rw [State.batch] at ok ⊢
    have h := ih ok
    have g := ih h.1
    exact ⟨g.1,h.2 ∘ g.2⟩

def State.same (s t : State) : Bool :=
  s.ok && s.prev == t.prev && s.E == t.E && s.F == t.F && s.O == t.O &&
  s.G == t.G && s.cap == t.cap && s.pr == t.pr && t.ok

theorem progress {s : State} (h : Reached s) (n : ℕ) (t : State)
    (hc : (State.batch n s).same t = true) : Reached t := by
  simp only [State.same, Bool.and_eq_true, beq_iff_eq] at hc
  have he : State.batch n s = t := by
    generalize State.batch n s = u at hc ⊢
    cases u
    cases t
    simp only [State.mk.injEq] at *
    grind
  rw [← he]
  exact (batch_sound hc.1.1.1.1.1.1.1.1).2 h

theorem finite_of_end {s : State} (h : Reached s)
    (hc : 3200000 < s.cap) (he : 3200000 < s.E) (ho : 3200000 < s.O)
    (hl : 3200000 < s.prev) : FiniteClaim := by
  obtain ⟨n,h⟩ := h
  refine ⟨?_, fun m hm hu hp ↦ h.done m hm (by omega) hp⟩
  intro i hi hix hci
  obtain ⟨j,hj,hjn,hje⟩ := old_below h.even h.odd (a i) (by omega) hci
  have hij := injective hje
  have hn : i ≠ n := by
    intro e
    rw [e,h.last] at hix
    omega
  exact h.past i hi (by omega) hci

end Greedy373

namespace Greedy373
def wheel : ℕ := 1232884686356031041377770274909023003025799307731255140370738413308152985476108325726986893754930196270376652446396096945374572461584688364788954943733306106924190517745295741817654404067578427718593629323002794368887081024194679246134792552797265178897047238166257895015581405215419567440003634099665426782747562754271025651061568517757494031698114759313452369563315813809403843614760521825834530259576823460164804951947823270773001245107033489208047191903290664945827423823731608059890138414948156491685493401866838456491856286179799000675021847327262204887796366357247941015140384630143165197154164162031514406614951964419071320845387120755644265047316731158237415579301849046536572865127252313996586366826497102907184932625267714927016516963160055830423219892010286811004769731651743084123476415403043479900592630

def slimPrime (v : ℕ) : Bool := Nat.beq (Nat.gcd (bif Nat.ble v 1940 then Nat.factorial 256 else wheel) v) 1

def slimSeek (test : ℕ → Bool) (v m : ℕ) : ℕ → ℕ
 | 0 => 64
 | n+1 => bif Nat.beq (Nat.mod m 2) 0 && test v then 0 else
    Nat.add (slimSeek test (Nat.add v 2) (Nat.shiftRight m 1) n) 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem factorial_wheel : Nat.factorial 1940 ∣ wheel^1940 := by decide +kernel

set_option maxRecDepth 10000 in
theorem wheel_dvd : wheel ∣ Nat.factorial 1940 := by decide +kernel

theorem wheel_coprime (n : ℕ) : Nat.Coprime wheel n ↔ Nat.Coprime (Nat.factorial 1940) n := by
  refine ⟨?_,Nat.Coprime.of_dvd_left wheel_dvd⟩
  exact fun h ↦ Nat.Coprime.of_dvd_left factorial_wheel (h.pow_left 1940)

theorem slimPrime_eq (v : ℕ) : slimPrime v = testPrime v := by
  rw [Bool.eq_iff_iff]
  simp only [slimPrime,testPrime,Bool.cond_eq_ite,Nat.ble_eq,Nat.beq_eq,beq_iff_eq]
  split
  · rfl
  · exact wheel_coprime _

theorem natBE (v w : ℕ) : Nat.beq v w = (v == w) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]

theorem slimSeek_eq (f : ℕ → Bool) (v m n : ℕ) : slimSeek f v m n = seek f v m n := by
  induction n generalizing v m with
  | zero => rfl
  | succ n ih =>
    rw [slimSeek,seek,Bool.cond_eq_ite,ih,natBE]
    rfl

theorem shiftEq (j : ℕ) : Nat.shiftLeft 1 j = 2^j := Nat.one_shiftLeft _
theorem ble63 (j : ℕ) : Nat.ble j 63 = decide (j < 64) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
  omega
theorem bleLast (j : ℕ) : Nat.ble j 3763599 = decide (j < 3763600) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
  omega
theorem bleAdd (j k : ℕ) : Nat.ble (Nat.add j 1) k = decide (j < k) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
  exact Iff.rfl

def State.rapid (s : State) : State :=
  let j := slimSeek (fun x ↦ Nat.beq (Nat.gcd x s.prev) 1) s.E s.F 24
  let e := Nat.add s.E (Nat.mul 2 j)
  let F := Nat.lor s.F (Nat.shiftLeft 1 j)
  let u := slimSeek (fun _ ↦ true) s.E F 16
  let k := slimSeek (fun x ↦ !slimPrime x && Nat.beq (Nat.gcd x e) 1) s.O s.G 24
  let G := Nat.lor s.G (Nat.shiftLeft 1 k)
  let v := slimSeek (fun x ↦ !slimPrime x) s.O G 16
  let o := Nat.add s.O (Nat.mul 2 k)
  let E := Nat.add s.E (Nat.mul 2 u)
  let O := Nat.add s.O (Nat.mul 2 v)
  let p := Nat.div e 2
  let b := slimPrime p

  let ok := s.ok && Nat.ble (Nat.add e 1) s.O && Nat.ble (Nat.add e 1) (Nat.mul 2 s.E) &&
    Nat.ble (Nat.add (Nat.mul 2 o) 1) (Nat.mul 3 s.E) &&
    Nat.ble (Nat.add (Nat.mul 2 o) 1) (Nat.mul 3 e) &&
    (s.pr || Nat.ble (Nat.add (Nat.mul 100 e) 1) (Nat.mul 103 s.prev)) &&
    Nat.ble o 3763599 && Nat.ble O 3763599 && (!b || Nat.ble (Nat.add p 1) s.cap)
  bif Nat.ble j 63 && Nat.ble u 63 && Nat.ble k 63 && Nat.ble v 63 then
    ⟨bif b then p else o,E,Nat.shiftRight F u,O,Nat.shiftRight G v,
      bif b then (bif Nat.ble E O then E else O) else s.cap,b,ok⟩
  else ⟨0,0,0,0,0,0,false,false⟩

set_option maxHeartbeats 1200000 in
theorem rapid_eq (s : State) : s.rapid = s.step := by
  simp only [State.rapid,slimPrime_eq,slimSeek_eq,shiftEq,ble63,bleLast,bleAdd,
    Bool.cond_eq_ite,Nat.ble_eq,← Nat.min_def,natBE]
  rfl

def State.fast : ℕ → State → State
  | 0, s => s.rapid
  | n+1, s => State.fast n (State.fast n s)

theorem fast_eq (n : ℕ) (s : State) : State.fast n s = State.batch n s := by
  induction n generalizing s with
  | zero => exact rapid_eq s
  | succ n ih => rw [State.fast,State.batch,ih,ih]

theorem advance_block {s : State} (h : Reached s) (n : ℕ) (t : State)
    (hc : (State.fast n s).same t = true) : Reached t :=
  progress h n t (by rw [fast_eq] at hc; exact hc)

end Greedy373

/-! ## Direct replay through index 574 -/

namespace Greedy373

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow11 : SlowOK ⟨7,50175,76204800,12,true⟩ 11 :=
  Slow.batch slow3 8 17136745230040439142542479011002655353663925252 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow19 : SlowOK ⟨49,562984349194239,2371261713408000000,12,true⟩ 19 :=
  Slow.batch slow11 8 17195284702137356008461530972964208404193095690 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow27 : SlowOK ⟨55,36592331280220159,207381735949127285145600000000,24,true⟩ 27 :=
  Slow.batch slow19 8 34330636135602852761711251003699007155610857492 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow35 : SlowOK ⟨17,38879603564478463,236363825822487349845081987219456000000000,30,true⟩ 35 :=
  Slow.batch slow27 8 42841158040601341929836851999111396092065898522 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow43 : SlowOK ⟨44,151125133837367093755903,2229223341407422125732104103815425891604889600000000000,30,true⟩ 43 :=
  Slow.batch slow35 8 42878798748139142862123283650278668766816532499 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow51 : SlowOK ⟨23,39652955824319100237555695615,140380954708436358757544622029188625008775252001423360000000000000000,48,true⟩ 51 :=
  Slow.batch slow43 8 68539987504724092833667696504727560692405663809 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow59 : SlowOK ⟨87,42285996849813541507320250367,43411576594621166519863759677402186975050120765704979440503619584000000000000000000,48,true⟩ 59 :=
  Slow.batch slow51 8 68629214960616711439755180046666691864769380400 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow67 : SlowOK ⟨64,41538427057795808489502546629492735,5187277193280704343704988835467881784935410280080903048238455772969954306949120000000000000000000,54,true⟩ 67 :=
  Slow.batch slow59 8 77160652011595584198731755307555371114394861630 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow75 : SlowOK ⟨119,872347123067894832276688902138363903,8386685933501566222055883835088121270960067670557121274125287930303893324716613036102647808000000000000000000000,60,true⟩ 75 :=
  Slow.batch slow67 8 85800805102371336568379014794302621076668078179 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow83 : SlowOK ⟨123,56702519094463710442659656478295588863,43782637230570169362496709334240931087838887705884469022810658678295365694880252328375026385311571640320000000000000000000000000,60,true⟩ 83 :=
  Slow.batch slow75 8 85806380309938710970238297439241555108800032834 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow91 : SlowOK ⟨43,11626302994406687300067770642025423044607,59631632010260692508390092074911392771714878701348111762491675589153502459834199355283776228016936333112498665082060800000000000000000000000000,84,true⟩ 91 :=
  Slow.batch slow83 8 119948845725193637432789501866417954840869138512 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow99 : SlowOK ⟨47,13993148195042248235207483408981062932496383,496884114256939634025817747193509412410851747008449712122399471057921165432311434634228074247739643565705927013815985028276517076992000000000000000000000000000,90,true⟩ 99 :=
  Slow.batch slow91 8 128517915247805919099831625022678109876621758548 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow107 : SlowOK ⟨169,751257572108889282781553262990206843633553161322495,25171503750017769320427354839382364281585307566452996619122406739668276638490514012711545641775363861862919619480429008507273848537972213574270976000000000000000000000000000000,90,true⟩ 107 :=
  Slow.batch slow99 8 128687966602046239386777309957843720653627287642 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow115 : SlowOK ⟨108,798037220890981412515303028487542994722114347466751,589441488077314801688063229834699307954671081198028619288167511663896327948280521651130649893869296395819458908376568477907231606543300063603201477537184088064000000000000000000000000000000000,108,true⟩ 115 :=
  Slow.batch slow107 8 154293427914882378435725935622418894654585006180 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow123 : SlowOK ⟨116,49091539716685465830441595073060512973654497846601187327,84531244093316394891287019876141993698007032420955221805218364572740967586207498203773734667840445397918020326681591492280847434930692368781435096644258827369022538320445440000000000000000000000000000000000000,108,true⟩ 123 :=
  Slow.batch slow115 8 154304578444353842887344185634891923660248035503 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow131 : SlowOK ⟨187,257702495217054586701388451058540897022939757586038128639,3289490172045272587094626619624499173672249734962885610109101876941744133629433703933606104946847995934951531559370395185882151291085371759205292209006286320996324408916125840567531816878080000000000000000000000000000000000000,118,true⟩ 131 :=
  Slow.batch slow123 8 168676028477065955666735102498922686918571438257 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow139 : SlowOK ⟨67,16070422782802043145190616812534946248301026922315413855404031,461562770786567509903299925919804517725573100052766792036303371260510082424091788066456980921893215335341358565650167598421586430860143918108225268616153215940731407354141878968960685790016521477529010176000000000000000000000000000000000000000,126,true⟩ 139 :=
  Slow.batch slow131 8 179926754445675413808784174207858100979257956472 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow147 : SlowOK ⟨207,52929376560956716929642631573697300844527806890426082096710680575,259875697898734278243822908883207485181531805888005460871774685270146544885479733115432309306527267238707981839480247751422336597212545155561317483604952896710150879617614594353495538520041283861076965367188010028761088000000000000000000000000000000000000000000,126,true⟩ 147 :=
  Slow.batch slow139 8 180121896863184043203734771586314143513992886398 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow155 : SlowOK ⟨73,277540748635301341683886870219288402472170339706406584717175422975,36702232221244729578847603167677955660330841483099208395332781521271025123048979004966610538185130071954548198001211517113062546515146040346359371975750275147789045718762135659606579728672557073005869295856426608042032983288576286392320000000000000000000000000000000000000000000,144,true⟩ 155 :=
  Slow.batch slow147 8 205625603024114853773535487097101280578805835847 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow163 : SlowOK ⟨235,55272380700074189167877010460434331480869588612190501582222163882016767,46856275433523543051046584674868143248487362518090613083180166338552405349282076329596931967951684964871772111446035226557464873598112140619185962882384767845370063910075312086114875803057118305448839289118665367649262628328084524287782460442992967680000000000000000000000000000000000000000000000,144,true⟩ 163 :=
  Slow.batch slow155 8 205851406152293307297956082579581093561783959696 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow171 : SlowOK ⟨160,282754253618414962204389196426906682066120558666592542366797561382194642943,30609962655394402423737020925292450403765529361322060249865867606443005588482253235492162499012797008442414277049845712235572919117338099243655319256937451689451779899045013352370445898404331582182468489695247182853210266761495690330520026769442277517648576747929600000000000000000000000000000000000000000000000000,150,true⟩ 171 :=
  Slow.batch slow163 8 214310365855813657377682322806872826415848505500 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow179 : SlowOK ⟨259,941107834939213827151396506806975831738621689402767825386568736244193606762495,42284650724330978207796948531248887911113746451733750138876087507499385144168453572665269534804832039366669818363401457808230870005387554276309976381908581096859462743248342701323025020968130757580828540069154689990449626414005258295316724629396095966924682477553305431413546077388800000000000000000000000000000000000000000000000000,162,true⟩ 179 :=
  Slow.batch slow171 8 231575340249785808702594153034981648445886060781 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow187 : SlowOK ⟨265,63990805050355048768062544978745666935848723189785567589756770432422304819445759,170105632783696682599000494265888611416409149126980202169090521056407382202800784966858461324727040534336812592483118342598898939597399384592383334855459010275153823505021460607053073552654133940006081493872554742787206021059027417908213469145325274397510080883182890322718768894082902122312813772800000000000000000000000000000000000000000000000000000,162,true⟩ 187 :=
  Slow.batch slow179 8 231583703050503131275399930973665403076919593130 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow195 : SlowOK ⟨182,1243368863418153709776970621614193000759731462686329213391218638042360699173016803737599,330691900386824454766125456297711174531233908850301069225476315868432398926649996526709169896644490078077483595296743433208784613747763861340540212525319441247908016488109762354763362691873847972736621144257689332470063837013826766755651991536568854859293975674079932185147096542038789422453964995753221997513932800000000000000000000000000000000000000000000000000000000,168,true⟩ 195 :=
  Slow.batch slow187 8 240031512405350312362002737011856903659589902425 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow203 : SlowOK ⟨196,5222941503385478983087423123614115579538144383966800761265950755345696833825478581157887,2521041548152137683817623813051378849631136862505539580582635885789017979483955761846510854419258966837828127089762479362239857901226300384382615056828374331302583461183451511300266088845336789571484723297279575830751646529120421697688752294831387405002891102260039105242591196690580993549919462724292197704457927107234304597426176000000000000000000000000000000000000000000000000000000000,168,true⟩ 203 :=
  Slow.batch slow195 8 240051025560057495325317743403031081895592108299 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow211 : SlowOK ⟨202,1087460469335632435643468617878573852008570795460719064627086207290254511150557168765239295,8603141658748835654648302756424142128898963913362481694147032726711687152792778585803207746274711814539672090606312818390132170678686068933119782899344201319318842751527859348606436010193773531471259824377838141053124688257594289025446333462698082791920394843410523953216714905036114899158415283115594885831775726690870624015657361694312512461209600000000000000000000000000000000000000000000000000000000000,186,true⟩ 211 :=
  Slow.batch slow203 8 265749871300592642929677768989079410302387415137 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow219 : SlowOK ⟨305,86897600972425858819701743242228481593689575994117396649199766031459340965484246142650679295,58560701008566341722279538887990305861980021768228800813624176806866175108252600915853388790424055402047669009929734215889413513923620989833733122017067696712148604956913192391998591849018397651562595898540406138659527798847531843760450826912787901423925292084911867773998285032776308514323327966701109503901845561379165011350115408586883761100417819002310282444800000000000000000000000000000000000000000000000000000000000000,198,true⟩ 219 :=
  Slow.batch slow211 8 283020420888840018006115369559388291139164629289 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow227 : SlowOK ⟨214,1135872972853839164007344427338315738161033281461720907588681021648123877445762420568298958618623,360534097599896144688161225597658125579974442254623858636954915162412820886865615946353957650067156476360225064346330783807291337830198920539084268742337941720366395157526729314890785391419090870998724899712003950595829582047762458944913554113096457504606506110084867542661017017075328022271565403310983071165189120436950663652098187083521318800596411577579668969970006285044678656000000000000000000000000000000000000000000000000000000000000000,204,true⟩ 227 :=
  Slow.batch slow219 8 291457079868429465113069155844867570931259879527 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow235 : SlowOK ⟨321,4479580331684089953177509159392975016276049431992626650468968673957043598071417165509019046962737971199,4383337958753911982256805217782321544622929257600356397343959804409080291781796374234352746709400882923962782094982208499849802961987610307656917467544797289702763198049030164216765552521168478040966808662697120113908605152099480779767541813086536175631868693279456347146168280770471302312462587674192505272395090733544556452671494496997815431536804450603477584802426078840302970802708847584608256000000000000000000000000000000000000000000000000000000000000000000,210,true⟩ 235 :=
  Slow.batch slow227 8 300169710296030020150185020629582377166667198787 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow243 : SlowOK ⟨113,4498445369185343431025221991101864637036950520784194568234904823474220761608379808467180661006288289791,21541548558234276996164785774650155470607877533598536471785411005807571381818166982519378091384864424101440283202429562365169856293143092162214104922308637844158624459026724251231146980130753964975788272922231832458098264977441882593202709753302032843064070929545968554104009114440993162960224452447423237703657958809119931364368098090114109463396490569686118523993652206372366713211509193059280023240038997127331840000000000000000000000000000000000000000000000000000000000000000000,222,true⟩ 243 :=
  Slow.batch slow235 8 317006786679772480248966459211883842283063439469 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow251 : SlowOK ⟨345,95278099450579470340181554425391630849936961409978714486433911082263724050869090205203368331260060499967,781876720956149658756461554963725730959804293135880435699794549919271252985157033271340828812545359500841788805651020400777661358706747972441822437090104158530119838343895387546158773573563183947763713447395933466021441646009707230647721985504656529154533493143727901523114686441031898727703484860359745978273055538093624044539347605216234112480292160488735436990643687733240691316370495901706805748790187903026589344727086305116160000000000000000000000000000000000000000000000000000000000000000000000,222,true⟩ 251 :=
  Slow.batch slow243 8 317330150078477733456188051583434949685750757598 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow259 : SlowOK ⟨371,4814590368917401230184300331510135602470113752166557658174595873088652927780291745503685463951705174984961818623,41159578923801956931737434892866081662039648870152743161867868752013210773363599618301704685217557447749955916980274063204822293464863767678978701168170809865792953991367646457058214672599756501020981644720985580611671518410471303242665309533543470633399517467958180162502025835955411279711037834594273081189710956918064643292417236130512970102644773023869263604977007509512181220867609249089542321042866763724970666468395001093947390248293293359104000000000000000000000000000000000000000000000000000000000000000000000000,222,true⟩ 259 :=
  Slow.batch slow251 8 317366388800059197573390414847018820250025294060 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow267 : SlowOK ⟨377,312736999049383070134383366522828290603479754066977456758391089294243676450116317835909331948311643571435390107647,2644063976169329960947564245439158239421935908257982282475539233665264687845534261591265824001796548947130982653145635292716295483644024420358572390652843677226513372998507514383015689592249180246182857122358601299576973752669463709619206220293090909335178810456709479097010834016369923750867065145246027915541044737820776138544885663493310423220828741478419489382757844469952843291098399561462369169721155091199253320620434256969662143024522528845528273394243972628480000000000000000000000000000000000000000000000000000000000000000000000000,222,true⟩ 267 :=
  Slow.batch slow259 8 317374751587484019602397311862409495176461646066 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow275 : SlowOK ⟨256,5043847689634697435411675678099166544477234955457390130411484015690743885972066683087427976203230395060320946454790143,74425935599910444646793624644985140335963428460176551647377100655254050361976990981088204874816955058890764441226652040291015926179264084303055981096331539758166070250281798620138800960102117202599754219698390113355196038426613704881127869025244209308007276806693532327897445206560379139273094720407904468302091740547781617065969292578186771735845648452726158940912575408961634771021196564581296482519944773731248024583270165827861552679055435565487448756830983921327182559083233280000000000000000000000000000000000000000000000000000000000000000000000000000000,252,true⟩ 275 :=
  Slow.batch slow267 8 360023574009759817116979550837977078349142653178 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow283 : SlowOK ⟨395,86138101692589084964183475084207241707066699876980022114298145341044699791194440673675263886925269542348986336040452095,3842233104629703203410506898099325110717234145499331796059896114902028902999143209789008297120627626588939982755114500483290829127567392788567454435003763437256111883664859367706641793603500023048911765800505439795619733777829924238859196947083950900956035244613711277287500100067574766415583833660545533674596181421815651290562444656397829133243019046150634847004869264796200780745487485037191835447476537728198177155788472386184836363075319681865854348273445518608372021484867009451289349529272320000000000000000000000000000000000000000000000000000000000000000000000000000000000,258,true⟩ 283 :=
  Slow.batch slow275 8 368780805879904928914877783006600124889768915325 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow291 : SlowOK ⟨405,104687431991384940939385596809737461682336563184599007166499867877149183277941960476159966079732174535701689580612378165247,503382932607628116043843101393424332402074930552283556355646291724647594865181240044058553306716493914296751618231024546646369139330742345469361197838450910328260506024790817366402123533303299823851228587958167052798146628274320038364285285596556715838601055047493712457285897938780215579926704731090909048438290797943597301726330621461552269943366879450244963203678965675130549421677949783976525046655094571580267498911443614091458029784461403957410045746183472643666695956097539887137162288198931861488183537985126400000000000000000000000000000000000000000000000000000000000000000000000000000000000,258,true⟩ 291 :=
  Slow.batch slow283 8 368794743864263542232977129366059863885139413256 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow299 : SlowOK ⟨278,106204170422826285072721792536069489354141927514319586333892572777644473526189837273312745558652967859287340982219225690013695,27307366317462526687743285089728945450036627850290803169984998099922706519354659073667628608889601777122563709022446781833977044671918358754671271026938140940534782198315270800210123172057945330882854273131340843187874161675330572315795632946625035162651237851591660784818453261370002277433646727433018737342401638852469873805578612247563596311086898091551000141532878994052575947988179955014320721171916084301814082949090086392058266419675699746267701152522505356260596525707076366522540330146422933700663450762225775190021459809402880000000000000000000000000000000000000000000000000000000000000000000000000000000000000,270,true⟩ 299 :=
  Slow.batch slow291 8 385744720535370360571362202454131589925037148434 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow307 : SlowOK ⟨425,108757363200788086008809521820802317595550892975703851072013513040493433026157760672056071495018932664187740791858180279762943999,2659770686364987490413303979173617243481611542154938849465000266603833526706559738762828477559835436587710090198866133290325399821217824219692633873756959229165433308377863881155661124258989088071739932872532642206971538890873746563527745088149758896966886236478656369810173525949892189872047505956756144779503298941160235654693210760832265059268131289349709313586896628854463126061100902497260019145582069492723177910726069453584376487394390663433802135313485359388784804010801845429404439566256765248256019981271539295900825357097186870317977352273920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,280,true⟩ 307 :=
  Slow.batch slow299 8 400222098998778891962350344046973631050305255835 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow315 : SlowOK ⟨435,445468826981356674905791587849803622182073266576774881412252697695969099709836491197616739152483062999308415396772361309330457231359,636975167766995323391445787095903261410249035205966041984742783411335998274795701157080970604069773436725655370129749251011688576802185996369386625511527661256158840073908981236141310050361397960518901653062648766526078399297552668022806399778093525902421616004956924630562487352227007857905328018768472174128336190638377218711581208107778013140726364985449369044939037914406346835485244296087537384852712260447683220017206993827694052144956399282288825131657410303086121328314865625645853128409875265466110671164010797577540855857844730806956141001566846673880189239296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,280,true⟩ 315 :=
  Slow.batch slow307 8 400236036972503349182434154055669414281727992090 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow323 : SlowOK ⟨300,5911688531262346771220578322927011680670155954686844093083708596546768359378159254938967232423378160329242228494289071059312838856146943,65352239233589856818622383947450161976664847814635798126273694447664025303173116292909975934164780778911378575498021131781529185154609236951746291761493011850547005164395853594861702556241975208683415219667970640529524130108978656564646514538222414309627266628734052478157386050837225197104238286559263588026900933532135796495677067119490790140541330050316797871841322843197779867718697841945945166945682416274648811359249508226392662136784467089597255571637094645677090871436913977188115404098435780720047700567088354238150975522346051523812496832269932234660043299394878593485282213888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,294,true⟩ 323 :=
  Slow.batch slow315 8 420029361399951986210183570850103913253633810728 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow331 : SlowOK ⟨459,1525809383988408854211854611120578405674211107855557318753424776419878002162868972610553499111367750419754726063838584468603314847359055167487,12163538010425806919951730654418779413491435542406116910092396200843859770233797209496176801725008107300015707371858829953910906105164220851948188883587188796335993413095652481849855013380080734950632569463268412077183011103807899458625644869280830394410729606380358856608537823892373792036574424564489152438548045675078411448429378671318347822775790340486709472670140608428434410986083107690013842607244386501480794149610878749928377938382665709960137344302822605461505285198945566797163948170587856668561162624492280760500112264298827598869301307923369492047612878969813221104732731341120435093698565373952000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,304,true⟩ 331 :=
  Slow.batch slow323 8 434523465403650238839689595702369331152542800341 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow339 : SlowOK ⟨465,7718335761951914805169107984155262541496639601939345509607720248369653193849187169340982910932501010390334853029861960890999470763971671228415,1791202458739005670231164549779077038237588440622419034483048604130952753101546913482009822834170500127068222723979193119043181719879762404074599257158851300780739532689980850488868950158712447456572396640665444580682099273573402738087370977430572004340115462461765229206976079976709480653595867280225543006030154576689313983902474614451641961700717494642048371827945900369550791582990620428111420718450823044697345073770657896822131315959710899447092928336643358917392509802518488157012894316680826342233729285133201904893890630135174431007589888817550787670690232682602490655111153265965189250429007902678086137388415844352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,306,true⟩ 339 :=
  Slow.batch slow331 8 437386326298748509613910214648635209862842990902 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow347 : SlowOK ⟨477,6763377307930153853029406863083429221075572307724075752303695922175233901244428097875552774628683477565557877055296090926723577853992854743941119,943953164024782307210930547481514640323091739285192642369353273113755749900615168552563451376507304110062430024711770286425592278629978597993514805224503645327012340003360860416055185187254906612391833583434456480630379990180151411851725208968197186823681174613024530897592105563077650617000437930376055366106109119341832923573678912219305535517903101855866652459387930122008014047660279289641265296118773500502776249033160739758697122444932080016066458933645989580041116891368349908370884485180025664296282322123564540730756980222056504786844247074101675422050541487055702037889960033634928316920335592633398338766617405135253823211918327808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,306,true⟩ 347 :=
  Slow.batch slow339 8 437403051865622808514905975085193638828928452930 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow355 : SlowOK ⟨332,1729968577082357865575671077708911229994301747068254845569759811120555169931498505376203708108760948326208410909163175383352466800787051560579366911,202726404110632033761910095083137796141116828897577503991515748935289232306725969896397818419028348284335407232200258565320585309433179915046752596328336378720972745910964628930917662048686049666777822158234288031299214355658571513226386116649803548694505129761070585164210949604998457567723505615779190297224001131470147457723120875562463408834071015950535648841242219218476771495300839571968384267901076400743943403570995642873209074331667566859915230824211344605726667574716738254831849763430150597806145449367008124097912092558249418922919272238661673731338169605400545531323178181587596121437681501992377908158457028460423820271251396793565356197592296325120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,324,true⟩ 355 :=
  Slow.batch slow347 8 462891434555961523604761511172974378129481320774 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow363 : SlowOK ⟨505,105287270067861582973836684904196659768073082610804259002644203452931548163772555701261149264383162790953690144104984039343292076124658018139183406645247,76793835186001823638950947504231871204523854205973127202759310761334857163711093261408930060423443997945708481513680178275651637897974428778281384541566514227069599661751378579243069930056946128581175347997792603742212117994076189035423233643607379654528967559148014376279144504895964977699284175688344378637671725037102286613208337171433558410943598622857387083812977734230982757641438454580497853991081654943703218566729580919675539036007642292561119134524288760199473762732901231848446363096975655371047617213472665073406049525460286703356156871689287914377719461271284408275971525702367526074021936395741810127335902244196694703495671993809132068971454428954757585302118727680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,336,true⟩ 363 :=
  Slow.batch slow355 8 480259549806089256188973972455567685790476866029 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow371 : SlowOK ⟨515,114497195453606435372454763830241476633130846023631793986861515631279897542969991630092927880652246074888456378434214706104712117748724947306489930196189183,69403334653030803370112030507050123081673153097939063203165320891521860571169207388687955227005510553528512080068760419043147458254737322402965841807195978767261225137087336641578317331340405543094031865743602874954489256322772408034339980432819976431591252426440168436250359698596944288509309021616025156565693015578179313251441337057450923827586761497612441253044111513581617121805585652123034933103996681912163163121205407010433171658210357636225055243510334970662018497255092845375800205983959977251827247670138958735054817789477154882870504167959307933060994407411329501510988255084397561790462528679466503753593860287260098492214724001009459338465442322442711647988722737785626775265963147264000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,336,true⟩ 371 :=
  Slow.batch slow363 8 480273487779814141889626153067056009631952617810 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow379 : SlowOK ⟨352,2286562080104307165503446813539588549284788108959611705389475916769111102900890894208869545935195557854155445966767212728897985794976553042689160011283693567,24517024296741012348409422724052659326504635475368192144594103222166669097424923406949374542512197747821267345348378648329228204556271053482877022273093760106243141709052870225130652151551254812544299106440979864392611246318988270411855263780552719029008995892468072950694736566456985947692138192578586048822424335036686202829193071512829869542829298871051756396914667348402503365459285508691944823311300083086111059220121552838093407165358902289520485048801721950573474819934064818684447029479409078254408331972536715236458435293224618190658293642065945141408672226598870641552180923601581516427860016714888451289355272481787953074072719183302141545551453931810049773585790187561751593726756339677716781180803402956800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,348,true⟩ 379 :=
  Slow.batch slow371 8 497173287819417970011940951676470453702883623258 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow387 : SlowOK ⟨179,9338411379857733519540888533564234364035716796303855739097394753073135741759533943282102088491349750869435481016001201093730346569818698818969022007719535575039,15387823165059675230607075452520692188094073841659427681472059435043402469980620734664072826137609166775170179164476235923227720774756858222322713466959526067381251084164638075501070414055707948155000963492395520343518447368573372452054215387347575405120491508965512433489924256205797240726393126513853801597162239199096272276165483652146198056062781880016628763635267073367369371152620162379552959325760183749417979415870217930160751312689716497387263906948453804899304029615507900416956157368212603206360541616096822502091732176254822055141705845897358752624803809553873215064382994663309339866374435278784549210453665456142918797187492875716406474787927203894328023830902287423430603893840413991164728571262391193839000800540995092480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,360,true⟩ 387 :=
  Slow.batch slow379 8 514059133340381122312560827773475575445257024013 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow395 : SlowOK ⟨368,599820846913652258763424067667349353340683463573431064379866992010180943591017627569012775203693072356400743986255814839692488729586339278242256457905256504754175,7445113313675123011116937660720627444828759413888632555254268013237344188976651066964839450951201402407626378611107763222640066269421212614877406618505412687194722742801123040127976680539472102217174194317118054531356385126074433934836610916034737276868433579737042541455036672739498003749998827371199421395289523744350326605510397974947093645893912354442625833677831264311370676093299026277268093657992348565651209080031885387874918536603223576474061157217505128195279107674388418135448784744291119004202599264072680245923257667570076701989553364860256589448682732352948400605993848928372092238985303357720353488274742891655117647968986686739114501618040631616038129336260201170522556108950180468387717629045082881196956074512734764297998116985977700352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,364,true⟩ 395 :=
  Slow.batch slow387 8 520031573449930232550148608715789227502358339944 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow403 : SlowOK ⟨374,7517384988769686168658611162709405839152830628722415792302488702977903469849830462909043197556305752053087229645324641393380317086124370884733666583338808018437406719,12328361469876618598172078676194642304834630783979270150533371165116839020866110488640201300249561514964565476089795734814342786025545409310704936683024640790009166790401466311391760493236140798399576648168183930705221340342325970335607960147904185754566695764442398145603654069678915788200178488128165928625231923767727892477635545715425341148342454162390831051379878758963674931069099461509844144952970628857732305368271998517366198915072456912360742287327987460754848265978524648120108142269487785946191757638964840067723151803298939940144008538970311457029917850487803205813651413098019668172861749475977841273868875043347223587050244242123596232613651502125424067551531223838572504109437151255544684768458109374926897818431675841176006077120688107191995925194957704396800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,364,true⟩ 403 :=
  Slow.batch slow395 8 520039936237355057114887088304643117207569936923 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow411 : SlowOK ⟨382,122692623028223026819071968835018167389518773969137196257001311797785578354608444260851442426794827043313011943981600410959321611530272713657868943373310506897155559522303,24388758609929524418784144343897824372164119792737000948987003728111600103299687266960366526166308221993765362626587861618237640024969391921566848045959765752868118476107174400966583711977466790570388151344534576058480153779668724381051196409305266171644407115436346669255364633590205829622383708938782918931430796909819332689496483924335385961346582251160829871450945387179796076823121066941273716720759054589516969867035760883191737293020925325962171168390297297231550455711515720575684788947913382145030087822035731607754642569343699464562338185785927334607438606629056599217439558871937896453117836656247297348632135225087434359792349105332547870249006135670953750841937817735124935555788388745209444711695220561159753984882215907637453031609766109269998368602145035747842467307439448391680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,364,true⟩ 411 :=
  Slow.batch slow403 8 520051086639197348474940478609278706554472084005 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow419 : SlowOK ⟨388,123795559220755908812942073136401245606139868320804028048736110657418056119158260923877867807865508965893491712615762363390093121668286424745723447426266601474589552350855167,9256660062952956460026714138290433340728651671994238579782291171323479802358961004270458674463900336723807800530795024951067449878964280742363900793203746653682567984033111787064889755806041337607959128690597626791711067348068254583566161629221081060748143590026140176699565509889908047267194272627132902541462830288729464303804395786925514339766763651855931904530804143134658778936488556787126451844581696247512281856999943665958286148904195130550216038384209022254968157513067203881508387185294356969760302097764497391973488399195847575115233238123216267527361984872414307935213218418532478986728695835222949705372485312100012310533485886632733960618627725758159418305928815648473467746134900575694158227484158651013080037639853665402924718116928513472010872216363710112858210582280347114640923826883479470080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,388,true⟩ 419 :=
  Slow.batch slow411 8 554313426216250438071023401893876760966287700523 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow427 : SlowOK ⟨589,2034200416641406959246436324672828714491698783661240840265871659455184349905504791091934461263789678992741181191676245798253447580561737194027381313049016317536047629023227936767,12336889197524752573349788422098487670716151353716269842047776089222003915869958642327806929398232610423564222087937130808542357308255876148225712636013262658140104664986403625673790574610051982810181273108533345804921471902139075194462930552813638896790598114984487415335505096550947836112339840108110668982632256000783253323835692043018747321291494783308968118362928463242546333608696850078304231324661502895777208529044103394117556197809675902453459528119142599197340974472853485622473533832187472416265722784946974648243684273886224690604370070802761926541947211928077083985167213591993296699293714421296239650933950613583859254587933329298589896972361943754037418473295274231930159947481074681112882923951070043927576288612847465239299414047375413663408232441751392716988844123908369362740904728003142217371176724594476607078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,390,true⟩ 427 :=
  Slow.batch slow419 8 557448077705318931103933435592817261791091757623 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow435 : SlowOK ⟨404,10172359946712438547973211276303299855407660694487515220842756354446460094969072297615342913380252356670020306543987164087177443183450230671058470567346638506438949964495854764031,12348205131839778190446169916277693720067656764476063898198361888819368819852531224222925029838983596675084702618187485315852116558572502126179935247045211144508319580478015087683657551190252025786042752305450880569502726790057307399940842495826978054134697082328913466480226174975329952718920433191915073575079403783145925587602809815072280792601759347991257661513923474159107293210209337773798283631391213606696885631536937165244881828672705125535745037710699007812347435958187005463951323451321583239067156707398818385698146860180784917326250368100187354788157329143978470921202353651737691315166108641871972443419469305129026892628081488240231288114104002907985732905226825382029544712309928736266395923781596523604310147170977355746895677964758536546454759046205465231612762565203503455763024597132188058985519573991775398420095578169123820011520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,400,true⟩ 435 :=
  Slow.batch slow427 8 571462716136527406909575614061898214580430444936 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow443 : SlowOK ⟨402,33854785351797865485936238826798098497161970229672603301285855564296067898323890594350568788489561444612016718572301629938072256163931679759981484812758130199890641992820012036915199,42658096267692904434529676672456880187842433716440166402623686052500157541904098251784294985702057215968912193297364079839645211300304540691505529025555058703093050896358145825486670186683417264289895366805348301427325386651897524266418895247912154747387506797297288568147072218927759212496503555525082452777311945099841716326233742092352538071285277405785258449124156331428466317818700122739382401859075482198718186285844771817128720912428194045169684390627039934007706163760485759985172051609575651784702607223552730679083222060674697302463425735763727919351574810165168484506510827974637077199474120743108873253506854480916718703987478791381154029035425114942307327270794994447893240688006004455199090790850843776782685912541648757370835829323586831565566455561646534397551718252932515954853654640620700944191204309181562954809176658205316108818606589794808349327360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,400,true⟩ 443 :=
  Slow.batch slow435 8 571459928548694517777118205965078754612950221385 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow451 : SlowOK ⟨418,34819448896379539911334802802044098248474135985962966187846861959876048190080258752285905443770774417396869305107705692341573773852040665733980238968989946266056108649524913191577683230719,175724983328458617639848972016882359750619464830088230472486569409107823726931914756523091120809826599229108322077463410825044578972677828031443269690490310589057487189314446947204260211863898852344007702421930223779502520618712691104964209143755434788929284354676461051582870547859749109316687707302066937170678111698385169610768724583987386098023496490508516154651815352326346049197422496835392828268271721127166623859197254065652348042460871724705376619409167345348209671763436881195534689487167414803621277049652989439244129204889038878803910263238221032074669470214625715511259482960558425977851499161557134126432573861896678582019030423472951481368860721019214724704907995301339432613507274471672694436697515989496666428331231490866999687888439465704643233606439136662245897026633249677781978390824443472114046539860231681875021547022404490768416280693314559047492664926743417166233600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,400,true⟩ 451 :=
  Slow.batch slow443 8 571482229312502245411875143337926301800280244829 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow459 : SlowOK ⟨625,2410646430909146647854547534473412885532949155773336737468202100075833018422963582969867960123174471271534912213696452414426951264451967210818637951163556928448735856125497108092686987952127,418351126522172704222414373828850407924033183997226903313549496850071879579506271436690054418287228619527768224181540648138695698477911289804634836486096469241867747409707504309329449625427401745122280769867917609705934411170411340556077979165310466229597672029307187355783634529970612708654186678414030563033532071679393865340625297136025310264994319516660082999262458451664962745097710919896399035523283975891580934973357359586134477115133629880559285808156177355434392024882696975035484595764779596319654549243291518981439863158619666650516308922232069166038338253463069566336490169275007890096714784791455361173595098988579187059885782740141618954185278333789789233027737243825407057060728019675083203474042222327331895896378838601179650343765698737323500203277474854394143763505071036010386450374746207796733624567740724280494627946691244600746052955996177394949553871700606204829739908859040471449600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,420,true⟩ 459 :=
  Slow.batch slow451 8 600315726034335838943186056637953248057625035367 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow467 : SlowOK ⟨639,2462408230419829591073886649875560666554159696777463914541214997118655558671642526698891515848005575471212313658109259693308964285537848923183763836992080473798637280907443084341518758714540031,2292441861087896347705223936019038669918292914847053308911145636970058732748818353680841842195154404967168296533684816767219853887288405246267101102871770003750371589775907218107044109726217305920035799204959338304404329005102384517418503436733091302361846539943211806928165040920864258521759443842285411818369387424966593314990783661533406117999826239826690959457943471138935025115110458236555620661974754870647101495456534621203131226812314160597847531706678594175109688431728549540283487178252800322876376788585592155772538391502129826727275780907787545627613678574489463966057221146764425494473772436639398719190988262890891058197066166045102617817191000865363380820816965517654175141732628851783770595557371254799562218369175847016445541083290427567147384002500142125324381431540498916498847592127876736087882633163700559636089712004534420450703828480786678278279825840815348096430879991151706284594065649419790256701440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,420,true⟩ 467 :=
  Slow.batch slow459 8 600335239199676838266898549771231289985845334442 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow475 : SlowOK ⟨645,151987054567538189727368112562188692711925393846724211941359924782577710483024035505821570395133968715615628032279040967147789023047460480877330873065775231376594711919373500942767594454217387933695,14599907020299900656480844563954228448487912154294245906966562968479424598360581115549078225191645553118987351364398840805800535219210831758813867865857031325050232996833628339255778089030747328275731047438720355251692675481451637246577657024363638037250116186489452384386652695145026004298400265030557580714455666191220363885506234229247546133517342135033886053743577726142137490384569518019958031256957891835796171504769626107335462389643320043783775780390072226268753725971181838679218291009793567702754751622593010913901656596864331407641164121064328458454878131522621837944722153172814548174768666522381561904130271666736453427754181375878912884408082788021466607799544902967325983597430280607130831537099257748625344985818468706264001569969292931376808532567662048836555142937160755305731488726461780995902127579125225228284223405843533975647179698058388025564335579618730501526556411619996270924183266617981103718443742511291617660370944000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,420,true⟩ 475 :=
  Slow.batch slow467 8 600343601989760139105178829101782017063920243124 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow483 : SlowOK ⟨452,39031865014095892605887962137663320884211647774464980332036121034496139290455890539452124922349735447921097982931667938418728930287515301131491699250545412213216543450728170293809915816264783127117823,36687559554018728686177665577045526056380343586074752137395441901639743656239332957834896283168409619057564953667349037434132655386824688655835004767589407096406374352047942763639288958056817803966131822151511424086604248359914076353225740680381062577074431651746367086846011624273130926630886421668715413021444603869322825304583151457155845450458523419059373557201413162862366127293137053103425537156973066421671206081215371784068446442666995494879235345115973841785501652359058521899982554839430482157087358394963141289408926658658007123573683221267618563581958261339506207647555324227480929387224627321542344117034055747376880049527375848713265682764839312723806602312146269513983834607692355892603123007058662464078950757213385188312330265003024959801790698445947457755779408752082100907526467530126916218917524006165936203770561330905207050786866123219170215436512939263704199269144505325335158069451473944781749359603132876915289138021778748452282427957575680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,440,true⟩ 483 :=
  Slow.batch slow475 8 628619580621296500933885264676571913831264457150 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow491 : SlowOK ⟨227,13051690658947661740748615590860768520396389820363796439858296177408567572991162224440746843745320413539833629552072668949706251950045034394442703721847971201416069485516126964686513674102267894139191295,150415341712549983827785876223770871653279505375915698008175344803085502229988897940452067019807193976100091464825270860906459520242512053615807434299075344063384603077073902222709967634645778745416150940374238859881008960992879759620348116886047387428763271689183943280452663242533255911744705497751072317401391040538683751947285496560888888382889979996680837742449906899486827373972536998370793220444880413500764403880398896048006097271581994038430763021226275377733402596393603739355558773617169328504994962069411705308974511594729453868461873955820096699472565651946809896126942540904392645123232393468980642327061091737017828845218378140841070255082620562228661559710759583159738006619302509491149885609554774387079608024767278224205577955329948859558663086724596542684663372173433986782970551833600919310347401667972907555931385760742192203057265602598068991049104840689640123348020949618230323509499452795792367669169883250745328135440871720672542177129719166374625838723235840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,456,true⟩ 491 :=
  Slow.batch slow483 8 651141939483212897723520015729358277830546743961 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow499 : SlowOK ⟨464,12710957231882779258309576856023910623442021170376240367956871403426452544682739474679629805141322185453911962366132374559637260369908116420240743403984060302385979752635482593757514354802491164171580735487,479241489100315096856220933268976369389086929664863354983500576594417553488364088732166899327727677481984992483075769256321605546040527579492293532256656507173308941512796279127021103188425819443750075394556909466292145625914589997392692284802617848082945902345057791131302886352734488718605869377103963013215110910791460783316148707481695027213510545736190412895849160048745550376867973747293440584662202956830162070386412358905180240821676764613803312963816472535412861025054236298869664021525550071479810353110706042401538205561700391675943579600499093007575576961884158615309457433518880851725834926348893342413512504583707127766085207628761909888884025968999231429664078428093709223854462137624938306195662430546366147884584352635150408540143639793199692724458921793608661540033368021442336037497409404228839806772967105388726007090616020220442507056167789376592212701078569086375424392983792586367393898473145688964752722694687981511891782745669206083581047003038624030715729307894010823405731840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,460,true⟩ 499 :=
  Slow.batch slow491 8 657181287280856030841953975208732196993460806088 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow507 : SlowOK ⟨695,167763016655414570616991293817875752166852235171506578729860862868316778165939501115027788427474562322583491845644639092061075618268007906354836665634096121995789774673826274180095245143935249988154693720735743,2535335341413581898701578829822218281519502750573439094859535859127183027995404243272153005488861830741069085554917617277584781210079288932686336566086900413697650905858534394861608088071438286377422093235576314263896101457635786410328654546723586602698370816419886337436005613101700016925747202585206030230251496560413526924223346727707006221127892692325937805936465022071751002999234742462985675850403755738114313367061844668427591105858991692285370697113652376468425858038492766437172306700342501830870249291380084542825693029935014521567812443540571804883066975159873416217423179644446757940884778848118968764917124638041711757846868064703843572456670561606606886666164991388032228929447163433568845980505381332091466473656097006196581852377736985747209967113270073715648515106704670474180544715254707562732097118313160371294889878943007942766611117966942002998999472105073666590963048459441586613865302550128017540315780127336518004416142237425472186656698312255705410050614239049505035174244773750810685309810900992000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,468,true⟩ 507 :=
  Slow.batch slow499 8 668921246437227770967454445150343120181376004781 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow515 : SlowOK ⟨699,45577529979240982738595849267118986497738145064230937162679863971391615208452044312467058663875144804493011299981134841368345069205370530121051675191291178868445569140224642228437543665694253510350431890591186943,30120284854620984828167568532280289627440509979809608054439695469642067028584538501572786326691281984789379486693470269143444557337265158470945743246662135087217217293998889151264113419296223335331923215890917103402756099421056344750198390684634390292883813616294992486228209170702174167071614820690553616615885391930885607185405704843524953356765170421535127175976379018234964538617815474685009596365480488067078373601382867952975954060387391706863438532759845531510846615487904877587562571976225028415208797349394219019433409882013030190699328048336780845775717638068184348046122620018477950458167750832515798737388390230272111065299153815812052789291777373660166580072473021167642371187400692834193980672124656144214038729729161871393456728995050082013727507445290268106185441070667771043474876960313219737388055952030247217409756349806760338584309498665215281225456420163048384661380335231941318410361090191337017066452191074527592509234230326933346261128291547643888883497363272738627010538354567785448197481379047296537528170460102000640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,468,true⟩ 515 :=
  Slow.batch slow507 8 668926821634161823394947292156732168107994862040 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow523 : SlowOK ⟨241,11659957600598049686726701510666443080032888429697798818934884097947168601076295658498657524150246859236776586674671630650257262051649242661540487575958221663434621011592276702713587215586668962512986210724286038015,67993644781638905830672701443141543096162806226349571574773183350276947037216984969704433972451079104643051070221508770836600038685424371127159924843764338475990140808232700711936717460773149876233713848901216260872864050295932580899063402510507826955132263848014714824952943301808847739801502900102926693418939644306989820079776484757342234767404569331660901216646540464604066869637911138248194627679031949204648654194245448884617038936528972988149831062652622808610984913572739496148603627131696547604490011796198458863038166444915295737673488560033627855354319870200390969496979280694714115383455534451042488388653350563931130318444398780859023318149913628356660906048599281631478641135424086045649745011657150149916318010634755167106354596587141305459647054972713962043327914030276810080388582463983972827948264753595898955444004989073722103004254141042396972140004486663465481059463749200835128142899605227920582441627428088042638572775244505155577715383358618872415997583167831462358047517558457037205638325050716852560104327293002884782444397420198494208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,484,true⟩ 523 :=
  Slow.batch slow515 8 691124442532086730373884812255256718367799071198 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow531 : SlowOK ⟨723,45041789761831666230714234332489611102536893818069872867394298314144262643540866694427071633615757564677172077189102193674198098213730218451072831607052639117324286938101377606392523132517572904590760680818140319318015,1010692119806016691559364293044324977202606588635721804069422278991048280343621117132637894025813563643998572947604799189399312208892185043431119079502605741375473888818353461567864231723218085414383479679448281903754108940098697142505775688495489314805930030264807181243231615791477786681310361619453416791447504848109170333633482832881793309371548612596381822160096069360137527745653915188501989000941579610228178787860804275092909233643420915519894926235816907081518902548639855368063953859775460152892424472855258442149395323266381591007028095349611663925399214609784193757982026410706087460965544099091439934672180870756076359785684021524163926104214988544155337473974553838095476002450464123255430665862004342491913362202280158153763097939109680276365182372470062940099751673261437916079134156382584387543808437959560054324665521893111092401316931878941399287382049112219405175991795388318158808579599755479101921034012176361028880791340765124411531221007436198614259947297233246714350193191855282660776611413821708715365335886371801089700206532710579218230709197563797228748800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,484,true⟩ 531 :=
  Slow.batch slow523 8 691796257631956439262009182127964220024862249444 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow539 : SlowOK ⟨731,14352643760248386719133035204408279996909982298784851316282911112098967718532887904230428904385019379893660357862818389267004678202718557125221555060588582974493561810784248268208764133143087997270905235282084382063460351,16969958829198127147814625082819675309245124992946234231129632331518332272701118154262876539030725755865512082970250854493415963166576796935353699341501785732618857899272952578925322830511383990850559227642393048547672605848205760104067119338775835301022376980187427234164937729859294234828562737087621135319516559262183108516333810563624317453429404422942655353917660033276571716742873023163915693790773929788276487494564985798138983625509616266100881054569270225856821189044463720063084465359148558029462330784902345950983917263136618135632185167191126448812213906927159574420854403758615168904349666581618650875575859740882111072846633699658803070227797966031899094160763615977756381735146827142212847705574865404083917517017974320981503047711156550626732528131755783292909919819882905583411103557697319130336043780465503406830026017672923375639972317592414841050948473586560921277918910723835165736647466240564892362053163538029649607587663410906255101648977201086585002743639783663480842681432057973131267023531331133389352134770800303757528354736696402260708087344188299007255584991801853870080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,484,true⟩ 539 :=
  Slow.batch slow531 8 691807408017847999743245982872977571445401424366 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow547 : SlowOK ⟨506,185992615908448619865799644947432380848863673201196274316866400470005664135768780012955415918577483657620572064864946076166363357044787794903291848847906663072252410526908370328424101397563296157128167188150823159323636531199,109592219635154050463406537345240002757261653909717423607056457446108919821982143370866077392438130828902659129558094322314802106029426560385592158865054432741471475886570581936208079884353486643175254609722030011859714707912065898472615925536292274889622754912556486181407926299140496368124916082835995761375869083626253118911912684116834841418000475725722480357510692936367537677979929650964128377274506069104013552426534376438608058132872839477890383271922445960688635447580936549303134770792705071248716622983386948916823862614612173853760261394147676830400921734713361682697653333543801744141381401121597136230846053767347568997795232487712875984367371285728533271188276371714449730143991523643053720893462344911057152799337274692298608335922785372207648100196050704253821680027257319432531432553787242500999392604222078405558127157264093766451875900393802357424199562564910492036393430955411033490978193990922990245049449101525440488040952458822970434287530038738294505561299689833085913958617594614514238950313431755769070818706846516146159473587087063065750374235527011724185196696958597877202672571501550501888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,504,true⟩ 547 :=
  Slow.batch slow539 8 720038785190888749406235558913118244014325731826 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow555 : SlowOK ⟨514,48520089435750195575721943453589624404147317072314935338124387186507691440835902635814635519927915285563065050457568025332079994321793421452672946600677068873594120375667579855298199672515582675727700995165654475430866902277160959,2363697287634876109893570781426191693125186892138364868364718039969444940334601703766772723291077047963474530347577322647520378908765906413974425381576101752550687020775110270771257120605104195282495298846071861798161590905698418664577712913807872573976498632803328479426803719654109267009364512495240537756697190092365362935919550960958448612937533692766003223107476682273010165936863326163845917369660520983567085391844903647734483554399885698485494703949586863226029217271898987045804642002598024252610559222836109477740093181648109931377886719583389701563446284409469097456113733292765472161014409105651591509477939726851052097608949836600226467378816303963219385482211660588684669156891936548805348048476396471895736921491888404584838764895010975322143687367963782236784440886668404651931815595415360069888317359406726830019047169652052801938844584954041506023512405620784153475627762803348552545375670365642529795105897767408601066931473348829962829799485958542590905382002838297770528596317376946191101750897642584629710080170964211157345842265537312025789080181236512496478763330101854603146039647714934631549532089663655479900897280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,504,true⟩ 555 :=
  Slow.batch slow547 8 720049935587414126248440482266821295809967416037 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow563 : SlowOK ⟨771,12471933985201307813136127174417279276551786880250426766899533446235729446106990782529676599799006580984253421771374073008979240566559841768929077361461408068251390610759371752018126713797621065344754589573897588649493473684707344383,28089620188050360512057294503454714542846600627987236880126517296956613148924837114254706159531035389849963749115524118970645009444430002042579290206473828167739183057567926317431159106238501530928227165978836510918815642134563575729218686670809544032479160269257951688287964716040094660866727247044150635607499409190773094149912342304830484109530929458894447894321218252185410007540764114263505282610024891681514462892727260900023384001211758216283753828369700542190654302158840226278524058871388996039010881650980776562105837221438723837188323784110577462563764106878297259193779603822154641777842262144212736885416082781445168608269701526701896029524882399348995095367315189191851902923577793470547759867891906153887294307163743131191727312336234962878765546039157422336573913286242353163590073401140140139818839312906347742034189787902107607005055174682912879686540857496972785229123657215888990220771595357180559504777136607437831125746276390337682758531435979140679827220101381488385482909465349845766686045000692025624414431278176555432475978897519602817863256910638465541837030148567994796981191309517483838545016935035529947567521699752282874200457216000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,516,true⟩ 563 :=
  Slow.batch slow555 8 737535129630204144734813614867698472010236027633 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow571 : SlowOK ⟨528,212164573607379994596673613877906670446468750831885528374660101837336533236559233389061115586930582943209574629625662365177160643337886630929992869291234875780646973190361479416647453126765922115862983022809704880441423722626951413759,255200531020809144681978772978908496156701294032543000095983423183627219105479449436525363811132536085300565799781823287324216898933946397447544062258283786993817411178538965282197509744881450340127184435573632257505398247902078221108382766700429579030992292355373270320364805865076330907518851621528846403617598182840539916484251262647533436635650103071874712266756382403795914510507093011397499183924589208845735848237274687257723926400743975916334208980681382363853419636447591776809005188500755489567021664840285175657801059488095878048772854203132985473804990372404743015678284227223692013923062607013703251893844392966456203863402585510690242938769656054889645760993383835988236243462921133011171381944966668593559159344941936427050403182816667742217906017244415495848078439976144419656306776127621882568120665771976834567675100120870003574084156373945867048703949387337548353068004359954900426918506175626033199690364490487929937271830458837712814176333030985980357241407036748477859791920162674678464800714198525666455155774343193991991156647089355854056849262349937922039580666454778040313625468380958284148023593271038262896583651436977797028822820401404737832777416704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,522,true⟩ 571 :=
  Slow.batch slow563 8 745759931724474653229092839991211235858695328268 _ (by decide +kernel)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem slow574 : SlowOK ⟨777,4186610889897194868578061104341913211904096954650628852890633319184026972117198838798096714362336299705587838541523160646649777925881776764130366403296258490830802247822401969773702295776096140183542718814578786514765014153446968786943,81868327799470263405887343551846115777984813558626854105361481197473380052765616324442842345357679464839060655564350912755375907935841014961708160697016816284778755567901188277139308304182871820298297365660176872471409182873004214310786980473670141948846537077680821565040326517868428304368738524997937710992061460879263376802748640214816099997382186708956376976428324807573905337011530332985387624228016378951819971657159237299530963012119403466520255077660497655510353380838191077524411096380990476045545654410546835948170823305770562797087551140636519708666786173417537835382163423310518125829598345099369933070512762325195220534817510797803574827854876274712037811230219924651187827020542664840772449216231487835147092382265779756378405070543555183536826828152948318623908605063562730064299017218673338651634283898443510809541826442024095937866161623920270409765556476418391638288732267993488457406452511955769694200336931644883018997503838476833682410639494576972188743239804974841329936469390266835224761284466879891813557307857738889198823132474698887087878702793367461890918257402886130784830647120356733745103127241113142026841406415145962917068390496542435882707616950869032960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,522,true⟩ 574 :=
  Slow.batch slow571 3 588574632956144395 _ (by decide +kernel)

end Greedy373

/-! ## Checking 512 pair transitions per block -/

namespace Greedy373

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r0 : Reached start := start_ok slow574 rfl rfl (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q0 (h : Reached start) : Reached ⟨42077,33300,0,42069,16,33294,false,true⟩ :=
  let h := advance_block h 9 ⟨2183,1554,2,2185,0,1548,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3545,2580,0,3549,0,2574,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨4881,3604,0,4885,0,3598,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨6215,4626,2,6219,16,4620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨7533,5652,0,7535,0,5640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨8855,6672,6,8857,0,6664,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨10167,7698,2,10173,0,7696,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨11459,8724,0,11461,0,8716,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨12767,9744,6,12769,0,9738,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨14063,10770,2,14061,2,10758,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨15355,11796,0,15357,0,11790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨16645,12820,0,16641,4,12796,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨17927,13842,2,17931,0,13830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨7433,14868,0,19195,0,14868,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨20491,15888,6,20493,0,15870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨21775,16914,2,21777,0,16896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨23069,17940,0,23065,4,17934,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨24343,18964,0,24345,0,18960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨25607,19986,4,25595,66,19944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨26883,21012,0,26885,0,21004,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨28147,22036,0,28149,0,22008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨29427,23058,2,29431,0,23056,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨30673,24084,0,30675,0,24078,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨12553,25108,0,31937,0,25108,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨33227,26130,2,33229,0,26128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨34505,27150,14,34497,16,27144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨35745,28180,0,35751,0,28170,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨37033,29204,0,37029,6,29188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨38277,30228,0,38283,0,30212,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨39545,31248,6,39547,0,31236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨40789,32274,2,40791,0,32250,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q64 (h : Reached ⟨42077,33300,0,42069,16,33294,false,true⟩) : Reached ⟨82097,66066,2,82099,0,66060,false,true⟩ :=
  let h := advance_block h 9 ⟨43339,34324,0,43341,2,34320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨44593,35348,0,44589,6,35340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨45847,36370,2,45837,50,36364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨47081,37392,6,47083,0,37380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨48333,38420,0,48339,4,38412,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨49605,39444,0,49609,0,39436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨20233,40468,0,50861,0,40468,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨52123,41490,2,52125,0,41488,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨53373,42516,0,53375,0,42490,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨54627,43540,0,54633,6,43530,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨55883,44564,0,55875,22,44560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨57147,45588,0,57153,4,45570,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨58415,46612,0,58413,2,46590,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨59675,47634,2,59677,0,47628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨24329,48660,0,60909,0,48660,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨62153,49684,0,62155,0,49680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨63383,50706,2,63385,0,50700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨64629,51732,0,64635,2,51700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨65889,52756,0,65891,2,52740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨67127,53780,0,67125,2,53764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨68377,54804,0,68379,0,54792,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨69609,55828,0,69613,0,55800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨70851,56850,2,70857,0,56824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨72131,57876,0,72129,2,57858,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨73371,58898,2,73359,80,58888,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨74621,59924,0,74613,22,59920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨75865,60948,0,75867,0,60940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨77097,61970,2,77099,0,61968,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨78355,62994,2,78357,0,62980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨32009,64020,0,79585,0,64020,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨80843,65040,6,80845,0,65016,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q128 (h : Reached ⟨82097,66066,2,82099,0,66060,false,true⟩) : Reached ⟨121723,98836,0,121719,4,98826,false,true⟩ :=
  let h := advance_block h 9 ⟨83333,67092,0,83335,0,67068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨84575,68116,0,84579,0,68110,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨85807,69138,2,85809,0,69100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨35081,70164,0,87045,2,70164,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨35593,71188,0,88285,0,71188,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨89517,72210,2,89523,2,72192,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨90773,73236,0,90775,0,73216,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨92017,74260,0,92007,36,74244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨93275,75282,2,93277,0,75264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨38153,76308,0,94509,0,76308,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨95767,77332,0,95763,4,77308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨97005,78354,2,97009,0,78328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨98215,79374,22,98219,0,79356,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨99463,80400,6,99467,0,80388,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨100701,81426,2,100705,0,81420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨101945,82452,0,101947,4,82440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨41737,83476,0,103185,6,83476,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨104413,84500,0,104415,0,84474,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨105659,85520,6,105651,20,85500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨106897,86548,0,106899,0,86544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨108115,87570,2,108117,0,87568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨109355,88596,0,109359,2,88588,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨110593,89620,0,110589,6,89610,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨111823,90642,2,111825,0,90640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨45833,91668,0,113061,0,91668,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨114291,92690,2,114297,0,92676,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨115517,93714,2,115519,0,93704,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨116757,94740,0,116761,0,94728,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨118007,95764,0,118009,0,95760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨119229,96786,2,119231,0,96768,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨120461,97812,0,120463,0,97776,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q192 (h : Reached ⟨121723,98836,0,121719,4,98826,false,true⟩) : Reached ⟨161133,131604,0,161135,4,131580,false,true⟩ :=
  let h := advance_block h 9 ⟨122951,99858,2,122955,0,99852,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨124187,100884,0,124189,0,100878,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨125421,101906,2,125425,0,101904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨126657,102930,2,126659,0,102924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨127889,103956,0,127891,0,103950,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨129133,104980,0,129129,6,104970,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨130355,106002,2,130359,0,106000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨131583,107028,0,131585,0,107010,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨132819,108052,0,132823,0,108028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨134045,109074,2,134049,0,109038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨135267,110100,0,135273,0,110094,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨136527,111122,2,136533,32,111090,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨137763,112146,2,137765,0,112108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨138999,113172,0,138995,6,113140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨140219,114196,0,140223,0,114192,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨141467,115218,2,141463,4,115204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨142701,116244,0,142695,8,116224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨143913,117268,0,143917,0,117260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨145141,118292,0,145131,32,118284,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨146365,119316,0,146367,4,119304,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨60169,120340,0,147599,0,120340,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨148819,121364,0,148815,4,121360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨150071,122388,0,150069,2,122340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨151307,123412,0,151305,2,123408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨152549,124434,2,152551,0,124422,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨153779,125460,0,153781,0,125442,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨155011,126484,0,155001,32,126480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨156231,127506,2,156233,0,127482,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨157461,128530,4,157465,0,128476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨158681,129552,6,158683,0,129522,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨159913,130580,0,159909,4,130572,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q256 (h : Reached ⟨161133,131604,0,161135,4,131580,false,true⟩) : Reached ⟨200377,164370,2,200379,0,164358,false,true⟩ :=
  let h := advance_block h 9 ⟨162349,132628,0,162351,0,132604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨163583,133650,2,163585,0,133644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨164811,134676,0,164815,0,134610,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨166017,135700,0,166023,2,135688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨167255,136722,2,167259,0,136704,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨168459,137748,0,168465,2,137724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨169677,138770,2,169683,2,138762,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨170931,139796,0,170925,28,139746,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨172143,140820,0,172149,0,140784,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨70921,141844,0,173385,0,141844,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨174607,142868,0,174609,0,142860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨175809,143892,0,175813,0,143880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨177069,144916,0,177073,0,144858,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨178275,145938,2,178279,0,145920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨179523,146964,0,179529,0,146952,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨180759,147988,0,180765,0,147942,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨181963,149012,0,181965,0,148980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨75017,150036,0,183201,0,150036,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨184425,151060,0,184429,0,151050,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨185663,152084,0,185655,22,152080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨186905,153108,0,186907,0,153088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨188125,154130,2,188119,8,154096,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨189341,155154,2,189343,0,155148,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨190563,156180,0,190567,0,156160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨191807,157204,0,191799,16,157188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨193041,158226,2,193039,2,158224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨194273,159252,0,194259,130,159240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨195481,160272,6,195483,0,160218,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨196697,161298,2,196695,2,161260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨197919,162324,0,197925,0,162312,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨199149,163346,2,199155,2,163340,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q320 (h : Reached ⟨200377,164370,2,200379,0,164358,false,true⟩) : Reached ⟨239463,197140,0,239469,2,197128,false,true⟩ :=
  let h := advance_block h 9 ⟨201575,165396,0,201579,4,165312,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨202809,166418,2,202813,0,166410,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨204037,167444,0,204033,4,167440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨205245,168468,0,205247,2,168456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨206485,169488,6,206491,0,169476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨207713,170514,2,207715,0,170490,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨208943,171540,0,208941,2,171504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨210183,172562,2,210185,64,172540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨211415,173588,0,211413,6,173568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨212621,174612,0,212623,0,174600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨213831,175630,14,213837,0,175620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨215065,176660,0,215061,4,176656,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨216271,177684,0,216273,0,177640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨217491,178708,0,217497,0,178650,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨218705,179730,2,218707,0,179700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨219951,180756,0,219955,8,180744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨221163,181780,0,221169,0,181776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨222401,182804,0,222405,0,182796,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨223623,183828,0,223625,0,183820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨224839,184852,0,224835,6,184830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨226067,185874,2,226069,0,185856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨227279,186900,0,227283,0,186850,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨228499,187924,0,228501,0,187896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨229743,188948,0,229749,0,188928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨230987,189972,0,230985,2,189924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨232205,190996,0,232201,4,190968,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨233401,192018,2,233403,0,192000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨234615,193044,0,234617,0,193032,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨235827,194068,0,235831,0,194044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨237037,195092,0,237033,4,195048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨98057,196116,0,238253,0,196116,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q384 (h : Reached ⟨239463,197140,0,239469,2,197128,false,true⟩) : Reached ⟨278519,229908,0,278517,2,229878,false,true⟩ :=
  let h := advance_block h 9 ⟨240689,198164,0,240687,2,198150,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨241929,199188,0,241933,0,199160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨243141,200212,0,243143,0,200208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨244361,201234,2,244363,0,201228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨245589,202260,0,245595,0,202240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨246821,203284,0,246823,0,203280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨248031,204308,0,248037,2,204300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨102667,205326,22,249277,0,205326,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨103177,206356,0,250481,0,206356,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨251717,207380,0,251715,2,207372,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨252929,208404,0,252931,0,208362,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨254145,209426,2,254151,0,209418,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨255365,210450,2,255369,0,210420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨256591,211470,22,256593,0,211468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨257789,212496,6,257785,6,212484,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨259025,213522,2,259027,0,213520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨107273,214548,0,260235,0,214548,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨261443,215572,0,261435,18,215550,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨262647,216594,2,262655,0,216588,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨263865,217620,0,263871,2,217602,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨265087,218644,0,265089,0,218640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨266317,219668,0,266319,0,219664,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨267549,220692,0,267553,0,220674,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨268765,221712,6,268767,0,221700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨269999,222738,2,269997,2,222696,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨271225,223762,4,271227,0,223744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨272459,224788,0,272457,2,224724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨273659,225812,0,273651,16,225804,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨274873,226836,0,274863,32,226830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨276095,227860,0,276099,0,227838,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨277317,228880,12,277319,0,228840,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q448 (h : Reached ⟨278519,229908,0,278517,2,229878,false,true⟩) : Reached ⟨317429,262676,0,317433,2,262638,false,true⟩ :=
  let h := advance_block h 9 ⟨279737,230932,0,279735,2,230920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨280959,231954,2,280961,0,231918,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨282191,232980,0,282193,0,232968,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨283391,234000,6,283393,0,233982,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨284615,235026,2,284617,0,235024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨285845,236052,0,285849,2,235984,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨287031,237076,0,287035,0,237060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨288229,238098,4,288231,0,238092,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨289471,239124,0,289465,8,239112,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨290693,240148,0,290691,2,240136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨291903,241170,2,291907,0,241156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨293109,242190,22,293111,0,242160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨121609,243220,0,294315,16,243220,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨295525,244244,0,295527,0,244236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨296743,245268,0,296745,0,245224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨297949,246292,0,297945,6,246288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨299153,247314,2,299155,0,247308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨300363,248340,0,300369,0,248304,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨301593,249364,0,301595,2,249360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨302797,250386,2,302793,4,250368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨304037,251412,0,304035,2,251388,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨305265,252436,0,305271,0,252424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨306495,253458,4,306493,2,253434,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨307717,254484,0,307719,0,254478,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨308905,255508,0,308907,0,255496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨310133,256532,0,310125,16,256506,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨311333,257550,14,311337,0,257526,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨129289,258580,0,312545,0,258580,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨313773,259602,2,313775,0,259578,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨314991,260628,0,314995,0,260616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨316203,261652,0,316207,0,261630,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q512 (h : Reached ⟨317429,262676,0,317433,2,262638,false,true⟩) : Reached ⟨356377,295440,6,356379,0,295416,false,true⟩ :=
  let h := advance_block h 9 ⟨131849,263700,0,318661,0,263700,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨319903,264724,0,319893,32,264720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨321111,265746,2,321117,0,265722,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨133387,266770,4,322337,0,266770,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨323543,267792,6,323545,0,267750,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨324759,268818,2,324761,0,268800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨134921,269844,0,326001,0,269844,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨135433,270868,0,327195,2,270868,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨328435,271890,2,328437,0,271870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨329641,272916,0,329637,4,272908,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨330865,273936,18,330867,0,273924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨332079,274962,2,332083,0,274956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨333281,275988,0,333285,0,275982,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨334495,277008,6,334499,0,276996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨335717,278036,0,335715,2,277950,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨336937,279060,0,336939,0,279018,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨338143,280080,6,338145,0,280020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨339361,281106,4,339363,0,281104,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨340553,282132,0,340555,0,282120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨341789,283156,0,341775,156,283104,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨342993,284178,2,342995,0,284130,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨142601,285204,0,344211,0,285204,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨143113,286228,0,345411,0,286228,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨346655,287250,4,346653,2,287232,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨347853,288276,0,347855,2,288204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨349069,289300,0,349071,2,289260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨350291,290324,0,350289,2,290280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨351513,291348,0,351515,0,291320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨352729,292370,2,352731,0,292348,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨353951,293394,2,353947,4,293368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨147209,294420,0,355185,0,294420,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q576 (h : Reached ⟨356377,295440,6,356379,0,295416,false,true⟩) : Reached ⟨395167,328212,0,395163,6,328188,false,true⟩ :=
  let h := advance_block h 9 ⟨357575,296468,0,357567,16,296460,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨358797,297492,0,358801,0,297456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨149257,298516,0,360005,0,298516,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨361181,299538,2,361185,0,299532,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨362421,300564,0,362423,0,300496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨363631,301588,0,363633,0,301578,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨364839,302610,2,364841,0,302608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨151817,303636,0,366057,2,303636,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨367293,304660,0,367287,14,304624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨368497,305682,2,368499,0,305680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨369675,306708,0,369677,2,306702,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨370885,307732,0,370875,34,307684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨372077,308754,2,372081,0,308748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨373293,309780,0,373303,0,309768,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨374499,310804,0,374503,0,310800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨375745,311828,0,375741,4,311788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨376959,312852,0,376961,0,312840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨378153,313876,0,378147,24,313824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨379363,314900,0,379365,0,314868,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨380581,315924,0,380583,0,315898,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨381789,316948,0,381795,0,316900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨382987,317970,2,382989,0,317964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨384211,318990,14,384213,0,318984,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨160009,320020,0,385429,0,320020,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨386643,321044,0,386649,20,321006,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨387835,322068,0,387837,0,322062,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨389037,323092,0,389043,0,323076,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨390265,324114,2,390267,0,324108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨391491,325140,0,391493,0,325128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨392709,326164,0,392713,0,326128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨393953,327186,2,393955,0,327148,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q640 (h : Reached ⟨395167,328212,0,395163,6,328188,false,true⟩) : Reached ⟨433907,360980,0,433905,2,360942,false,true⟩ :=
  let h := advance_block h 9 ⟨396361,329236,0,396363,0,329232,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨397571,330260,0,397563,18,330204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨398785,331284,0,398787,0,331236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨399999,332308,0,400001,2,332298,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨401197,333332,0,401193,4,333312,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨402397,334356,0,402399,0,334350,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨403593,335380,0,403595,2,335364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨404795,336402,2,404797,0,336392,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨406015,337428,0,406011,4,337422,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨407187,338452,0,407193,0,338440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨408421,339474,2,408423,0,339462,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨170249,340500,0,409635,0,340500,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨170761,341524,0,410859,2,341524,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨412075,342546,2,412077,2,342540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨413281,343572,0,413283,0,343528,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨414475,344596,0,414477,2,344586,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨415707,345618,4,415709,0,345616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨416905,346644,0,416907,0,346614,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨418121,347668,0,418125,0,347652,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨419347,348692,0,419337,38,348672,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨420555,349716,0,420559,0,349704,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨421765,350740,0,421767,0,350718,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨422961,351762,2,422965,0,351744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨424193,352788,0,424197,0,352776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨425403,353810,2,425407,0,353808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨426589,354834,2,426591,0,354820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨177929,355860,0,427805,0,355860,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨178441,356884,0,429005,0,356884,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨430231,357906,2,430233,0,357900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨431459,358932,0,431457,2,358920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨432685,359956,0,432687,0,359940,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q704 (h : Reached ⟨433907,360980,0,433905,2,360942,false,true⟩) : Reached ⟨196873,393748,0,472587,0,393748,true,true⟩ :=
  let h := advance_block h 9 ⟨435121,362004,0,435123,0,361998,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨181513,363028,0,436347,2,363028,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨437551,364050,2,437553,0,364024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨438739,365076,0,438741,0,365070,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨439941,366100,0,439945,0,366090,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨441165,367122,2,441167,0,367050,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨442371,368148,0,442375,0,368140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨443617,369170,4,443607,52,369150,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨444829,370194,2,444831,4,370174,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨446029,371220,0,446025,6,371200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨447215,372244,0,447213,34,372240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨448423,373268,0,448419,4,373256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨449615,374286,22,449617,2,374284,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨450855,375316,0,450861,0,375300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨452071,376338,2,452073,0,376320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨453251,377364,0,453249,2,377358,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨454443,378388,0,454447,0,378366,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨455663,379410,2,455665,0,379398,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨456865,380436,0,456867,0,380412,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨458079,381460,0,458073,30,381432,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨459275,382482,2,459279,0,382476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨460467,383508,0,460471,0,383500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨461673,384532,0,461675,0,384528,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨462861,385554,2,462867,0,385530,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨464073,386580,0,464075,2,386562,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨465315,387604,0,465321,0,387600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨466501,388626,2,466503,0,388620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨467711,389652,0,467715,0,389640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨468943,390676,0,468945,0,390660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨470137,391700,0,470139,0,391636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨471369,392724,0,471371,0,392672,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q768 (h : Reached ⟨196873,393748,0,472587,0,393748,true,true⟩) : Reached ⟨511265,426510,22,511267,0,426504,false,true⟩ :=
  let h := advance_block h 9 ⟨473791,394772,0,473785,8,394768,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨475007,395796,0,475009,0,395788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨476251,396820,0,476245,8,396816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨477431,397844,0,477429,2,397804,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨478635,398868,0,478645,0,398856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨479853,399892,0,479855,0,399868,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨481069,400916,0,481065,4,400884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨482275,401940,0,482277,0,401860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨483493,402964,0,483489,4,402948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨484695,403986,2,484697,0,403956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨485859,405012,0,485861,0,404988,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨487081,406036,0,487077,4,406032,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨488293,407058,2,488295,0,406924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨489511,408084,0,489513,0,408042,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨490725,409108,0,490727,0,409038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨491941,410132,0,491937,4,410124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨493129,411150,22,493131,0,411114,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨494337,412180,0,494343,2,412168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨495565,413202,2,495573,2,413196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨207113,414228,0,496775,2,414228,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨497995,415250,2,497991,4,415236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨499201,416276,0,499203,0,416260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨500415,417300,0,500421,0,417260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨501627,418324,0,501631,0,418320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨502817,419348,0,502815,2,419340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨504021,420372,0,504015,12,420348,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨505235,421396,0,505233,2,421344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨506437,422418,2,506439,0,422400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨507645,423444,0,507647,0,423420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨508839,424468,0,508845,0,424456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨510055,425490,2,510057,0,425394,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q832 (h : Reached ⟨511265,426510,22,511267,0,426504,false,true⟩) : Reached ⟨549893,459284,0,549885,22,459280,false,true⟩ :=
  let h := advance_block h 9 ⟨512449,427540,0,512451,0,427500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨513667,428562,2,513671,0,428520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨514897,429588,0,514899,0,429580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨516073,430612,0,516069,6,430596,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨517311,431634,2,517313,0,431598,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨216329,432660,0,518531,0,432660,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨519743,433684,0,519741,2,433678,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨520939,434708,0,520935,6,434700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨522163,435732,0,522165,0,435720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨523359,436752,6,523363,0,436738,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨524567,437778,4,524569,0,437772,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨525783,438802,2,525789,0,438780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨527009,439826,2,527013,0,439824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨528209,440850,2,528211,0,440844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨529417,441876,0,529413,4,441868,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨530619,442900,0,530625,0,442890,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨531807,443920,6,531811,0,443912,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨533031,444948,0,533035,0,444924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨534235,445968,6,534239,0,445960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨535423,446996,0,535425,0,446988,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨536641,448018,2,536637,6,447996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨537843,449044,0,537845,8,449028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨539053,450068,0,539049,6,450048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨540243,451092,0,540245,0,451060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨541445,452114,2,541443,2,452052,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨542659,453140,0,542661,0,453108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨543893,454164,0,543879,130,454158,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨545069,455184,6,545071,0,455178,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨546269,456210,2,546271,0,456204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨547457,457236,0,547459,0,457230,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨548665,458260,0,548667,0,458256,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q896 (h : Reached ⟨549893,459284,0,549885,22,459280,false,true⟩) : Reached ⟨588533,492052,0,588525,18,492036,false,true⟩ :=
  let h := advance_block h 9 ⟨551097,460308,0,551103,0,460296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨552307,461330,4,552303,6,461328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨553499,462354,2,553501,0,462340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨554705,463380,0,554709,0,463350,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨555899,464400,6,555901,0,464380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨557129,465428,0,557127,2,465424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨558317,466452,0,558315,2,466444,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨559507,467474,2,559509,0,467428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨560749,468498,4,560747,2,468474,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨561915,469524,0,561921,0,469500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨563159,470548,0,563157,2,470544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨564341,471572,0,564339,2,471568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨236297,472596,0,565555,8,472596,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨566751,473620,0,566753,2,473616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨567935,474642,2,567939,2,474630,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨569145,475668,0,569149,0,475644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨570355,476692,0,570357,0,476680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨571571,477714,2,571573,0,477708,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨572797,478738,4,572799,0,478710,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨574005,479764,0,574007,0,479760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨575195,480786,2,575199,0,480760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨576407,481812,0,576405,6,481794,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨577625,482832,6,577629,0,482788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨578833,483858,2,578835,0,483844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨580039,484884,0,580041,0,484878,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨581235,485908,0,581241,18,485856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨582447,486930,4,582449,0,486924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨583663,487956,0,583665,0,487944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨584847,488980,0,584853,0,488964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨586075,490002,2,586079,0,489996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨587305,491028,0,587301,4,491022,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q960 (h : Reached ⟨588533,492052,0,588525,18,492036,false,true⟩) : Reached ⟨627045,524820,0,627049,0,524796,false,true⟩ :=
  let h := advance_block h 9 ⟨589709,493074,2,589713,0,493050,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨590901,494100,0,590905,0,494064,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨592089,495120,6,592091,0,495102,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨593315,496146,2,593317,0,496144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨594515,497172,0,594519,0,497154,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨595735,498192,6,595739,0,498190,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨596943,499218,2,596947,0,499212,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨598145,500244,0,598143,2,500220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨599333,501264,6,599335,0,501240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨600545,502290,2,600547,0,502284,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨601739,503310,22,601741,0,503308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨602969,504340,0,602965,4,504336,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨604165,505364,0,604167,0,505332,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨605375,506388,0,605377,0,506320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨606567,507412,0,606573,0,507402,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨607781,508436,0,607779,2,508428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨254729,509460,0,608993,16,509460,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨610191,510484,0,610195,8,510480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨611401,511508,0,611397,6,511488,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨612603,512532,0,612605,2,512434,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨613823,513552,6,613825,0,513544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨615017,514580,0,615015,2,514576,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨616233,515604,0,616235,0,515592,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨617461,516628,0,617463,0,516600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨618661,517652,0,618663,0,517614,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨619853,518670,14,619857,0,518640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨621065,519700,0,621063,6,519684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨622257,520724,0,622263,0,520680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨623453,521748,0,623455,0,521742,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨624663,522770,2,624669,0,522756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨625859,523796,0,625857,2,523776,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1024 (h : Reached ⟨627045,524820,0,627049,0,524796,false,true⟩) : Reached ⟨665539,557586,2,665541,0,557536,false,true⟩ :=
  let h := advance_block h 9 ⟨628247,525840,6,628249,0,525810,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨629431,526864,6,629427,4,526860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨630631,527892,0,630633,0,527884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨631835,528916,0,631833,2,528888,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨633055,529940,0,633051,4,529924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨634245,530964,0,634251,2,530944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨635469,531988,0,635475,0,531972,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨636671,533010,2,636675,0,532984,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨267017,534036,0,637887,4,534036,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨639039,535060,0,639045,0,535048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨640251,536082,2,640255,0,536028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨641443,537108,0,641439,4,537096,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨642633,538132,0,642635,0,538128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨643821,539154,2,643823,0,539148,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨645057,540180,0,645061,0,540148,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨646277,541204,0,646257,1024,541200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨647465,542228,0,647463,2,542220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨648679,543252,0,648675,4,543240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨649895,544272,6,649901,0,544264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨272651,545298,4,651069,0,545298,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨652263,546324,0,652267,0,546316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨653477,547348,0,653469,16,547308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨654703,548372,0,654693,32,548352,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨274697,549396,0,655899,0,549396,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨657087,550420,0,657093,18,550410,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨658287,551442,2,658289,0,551440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨659485,552468,0,659487,0,552450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨660705,553490,2,660711,0,553476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨661913,554516,0,661905,18,554496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨663111,555540,0,663113,0,555510,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨664321,556560,6,664323,0,556554,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1088 (h : Reached ⟨665539,557586,2,665541,0,557536,false,true⟩) : Reached ⟨704019,590352,6,704015,4,590308,false,true⟩ :=
  let h := advance_block h 9 ⟨666741,558612,0,666735,12,558540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨279817,559636,0,667939,0,559636,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨669119,560658,2,669123,0,560652,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨280843,561678,22,670327,0,561678,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨281353,562708,0,671529,2,562708,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨672727,563730,2,672729,0,563716,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨282377,564756,0,673947,2,564756,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨675145,565780,0,675147,0,565776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨676351,566802,2,676355,0,566790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨677549,567828,0,677547,2,567816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨678741,568852,0,678735,26,568848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨679965,569874,2,679971,0,569856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨681177,570900,0,681181,4,570864,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨682389,571924,0,682383,14,571902,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨683563,572948,0,683565,0,572940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨684777,573972,0,684781,0,573964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨685977,574994,2,685971,28,574980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨687193,576018,2,687195,0,576012,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨688399,577038,22,688401,0,577000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨289033,578068,0,689607,0,578068,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨690791,579090,2,690795,0,579088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨691999,580116,0,691995,4,580110,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨693205,581140,0,693207,0,581106,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨694415,582164,0,694413,2,582156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨695619,583188,0,695623,0,583140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨696813,584212,0,696819,0,584188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨698031,585234,2,698033,0,585198,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨293129,586260,0,699213,0,586260,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨700407,587284,0,700411,0,587280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨701615,588308,0,701607,16,588300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨702823,589330,2,702819,6,589320,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1152 (h : Reached ⟨704019,590352,6,704015,4,590308,false,true⟩) : Reached ⟨311561,623124,0,742517,0,623124,true,true⟩ :=
  let h := advance_block h 9 ⟨705257,591380,0,705249,22,591328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨706447,592400,6,706443,6,592398,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨707635,593428,0,707637,0,593424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨708863,594452,0,708855,16,594378,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨710071,595476,0,710073,0,595452,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨711279,596498,2,711281,0,596496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨712475,597522,2,712481,0,597520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨713687,598548,0,713691,0,598518,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨714863,599568,6,714865,0,599550,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨716085,600594,2,716083,2,600556,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨717277,601620,0,717275,2,601614,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨718455,602644,0,718461,0,602640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨719635,603666,2,719643,0,603664,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨720845,604686,22,720851,0,604650,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨722071,605716,0,722067,4,605712,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨723283,606740,0,723285,32,606732,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨724485,607764,0,724489,0,607734,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨304393,608788,0,725695,0,608788,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨726901,609812,0,726891,32,609808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨728095,610836,0,728097,2,610828,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨729295,611860,0,729297,2,611856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨730485,612882,2,730493,0,612876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨731695,613908,0,731697,0,613902,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨732901,614932,0,732903,0,614898,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨734101,615956,0,734103,0,615940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨308489,616980,0,735319,0,616980,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨736525,618004,0,736527,0,618000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨737715,619026,2,737721,0,619008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨738909,620052,0,738911,0,620044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨740127,621076,0,740131,0,621024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨741317,622098,4,741319,0,622080,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1216 (h : Reached ⟨311561,623124,0,742517,0,623124,true,true⟩) : Reached ⟨780929,655890,2,780933,0,655880,false,true⟩ :=
  let h := advance_block h 9 ⟨312073,624148,0,743705,0,624148,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨744883,625172,0,744885,0,625168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨746065,626196,0,746067,0,626172,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨747255,627220,0,747261,0,627198,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨748455,628242,2,748457,0,628236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨749667,629268,0,749669,0,629256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨750867,630288,6,750865,2,630252,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨752081,631316,0,752079,2,631288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨753275,632340,0,753277,0,632298,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨754499,633364,0,754501,0,633360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨755699,634388,0,755697,2,634374,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨756879,635412,0,756883,0,635394,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨758055,636436,0,758061,2,636424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨759275,637460,0,759273,2,637422,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨760485,638482,4,760491,0,638472,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨761709,639508,0,761715,2,639492,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨762907,640532,0,762891,256,640480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨764113,641556,0,764115,2,641530,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨321289,642580,0,765325,8,642580,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨766537,643602,2,766539,0,643600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨767731,644628,0,767727,4,644538,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨768933,645650,2,768937,0,645612,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨770141,646674,2,770143,0,646668,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨771343,647700,0,771345,0,647670,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨772543,648724,0,772545,0,648720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨773741,649746,2,773743,0,649744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨774949,650772,0,774945,6,650760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨776125,651792,6,776129,0,651784,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨777331,652820,0,777327,6,652740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨778535,653844,0,778533,2,653808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨779741,654868,0,779737,4,654862,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1280 (h : Reached ⟨780929,655890,2,780933,0,655880,false,true⟩) : Reached ⟨819351,688660,0,819355,0,688656,false,true⟩ :=
  let h := advance_block h 9 ⟨782161,656916,0,782163,0,656880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨783341,657940,0,783345,0,657924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨784559,658964,0,784557,2,658944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨785759,659988,0,785761,0,659982,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨786939,661010,2,786945,2,660940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨788149,662034,2,788151,0,662028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨789351,663060,0,789355,4,663048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨790555,664084,0,790557,0,664080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨791745,665108,0,791751,0,665028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨792977,666130,2,792969,18,666100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨794187,667152,6,794185,2,667128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨795377,668180,0,795375,2,668136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨334603,669198,22,796585,0,669198,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨335113,670228,0,797795,0,670228,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨798985,671250,2,798987,0,671220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨800181,672276,0,800185,0,672240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨801401,673300,0,801399,2,673296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨802579,674324,0,802575,6,674308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨803773,675348,0,803775,0,675340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨804979,676372,0,804975,6,676362,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨806197,677394,2,806201,0,677376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨807377,678420,0,807375,2,678370,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨808565,679440,6,808567,0,679410,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨809773,680466,2,809769,4,680418,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨810985,681492,0,810987,0,681438,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨812185,682516,0,812175,34,682464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨813385,683538,2,813387,0,683500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨342281,684564,0,814581,0,684564,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨815773,685586,2,815775,0,685584,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨816979,686612,0,816975,6,686598,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨818177,687636,0,818169,16,687630,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1344 (h : Reached ⟨819351,688660,0,819355,0,688656,false,true⟩) : Reached ⟨857773,721426,2,857769,6,721308,false,true⟩ :=
  let h := advance_block h 9 ⟨820573,689682,2,820575,0,689644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨821773,690708,0,821769,4,690660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨823007,691732,0,822999,16,691702,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨824209,692754,2,824211,0,692748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨825417,693780,0,825423,0,693756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨826627,694804,0,826625,2,694800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨827815,695826,2,827817,0,695796,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨829019,696852,0,829015,4,696844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨348937,697876,0,830197,4,697876,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨831397,698900,0,831399,2,698844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨832611,699924,0,832623,0,699894,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨833823,700948,0,833829,0,700920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨835015,701970,2,835017,0,701968,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨351497,702996,0,836213,0,702996,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨837399,704020,0,837401,0,704016,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨838581,705040,6,838587,16,705018,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨839785,706062,14,839787,0,706044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨840981,707092,0,840975,26,707064,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨842181,708114,2,842187,0,708090,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨843393,709138,4,843395,0,709108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨844605,710160,6,844597,16,710136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨845783,711186,2,845785,0,711180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨846965,712212,0,846975,0,712204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨848169,713236,0,848175,6,713184,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨849387,714258,2,849385,2,714220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨850587,715284,0,850589,0,715240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨358153,716308,0,851781,0,716308,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨358667,717330,4,852979,0,717330,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨854169,718356,0,854173,0,718338,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨855349,719376,6,855353,0,719328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨856563,720404,0,856565,0,720396,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1408 (h : Reached ⟨857773,721426,2,857769,6,721308,false,true⟩) : Reached ⟨896195,754196,0,896187,16,754134,false,true⟩ :=
  let h := advance_block h 9 ⟨858957,722450,2,858963,2,722442,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨860161,723476,0,860163,0,723450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨861363,724500,0,861367,0,724476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨862593,725524,0,862595,0,725514,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨863755,726546,2,863757,0,726544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨864969,727572,0,864975,0,727548,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨866195,728596,0,866193,2,728584,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨867383,729620,0,867381,2,729604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨868593,730644,0,868597,0,730608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨869799,731668,0,869803,0,731620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨871013,732690,2,871017,0,732688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨872187,733716,0,872193,0,733708,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨873377,734736,18,873379,0,734734,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨874565,735764,0,874563,2,735760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨875793,736788,0,875795,0,736740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨876991,737812,0,876993,0,737796,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨878187,738834,2,878185,2,738820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨879389,739860,0,879393,0,739830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨370441,740884,0,880601,0,740884,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨881801,741906,2,881803,0,741900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨882993,742932,0,882995,0,742908,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨884195,743954,2,884191,4,743938,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨885379,744980,0,885381,0,744964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨886597,746004,0,886599,0,745956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨887793,747028,0,887795,0,747000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨888993,748050,2,889003,0,748014,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨890189,749076,0,890191,0,749070,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨375049,750100,0,891367,0,750100,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨892585,751122,2,892587,0,751120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨893775,752148,0,893781,0,752124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨894979,753172,0,894981,0,753168,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1472 (h : Reached ⟨896195,754196,0,896187,16,754134,false,true⟩) : Reached ⟨934533,786964,0,934527,14,786954,false,true⟩ :=
  let h := advance_block h 9 ⟨897379,755220,0,897381,0,755196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨898589,756240,6,898591,0,756204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨899759,757268,0,899757,2,757260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨900951,758292,0,900955,0,758268,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨902151,759316,0,902155,0,759300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨903335,760340,0,903333,2,760296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨904515,761364,0,904521,0,761310,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨905737,762388,0,905739,2,762364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨381707,763410,4,906955,0,763410,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨908161,764436,0,908163,0,764380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨382729,765460,0,909395,0,765460,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨910581,766482,2,910585,0,766444,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨383753,767508,0,911787,0,767508,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨912981,768532,0,912985,0,768516,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨914129,769556,0,914127,2,769542,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨385289,770580,0,915341,0,770580,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨916539,771600,6,916541,0,771582,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨917731,772626,2,917733,0,772608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨918939,773652,0,918941,0,773610,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨920127,774676,0,920131,0,774660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨921337,775700,0,921339,0,775680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨922541,776724,0,922543,0,776700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨923739,777748,0,923745,0,777720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨924953,778770,2,924955,0,778764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨926173,779796,0,926169,4,779790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨927357,780820,0,927363,0,780816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨928541,781842,2,928543,0,781788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨929759,782868,0,929757,2,782808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨930943,783892,0,930945,0,783880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨932133,784914,2,932129,4,784878,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨392969,785940,0,933337,0,785940,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1536 (h : Reached ⟨934533,786964,0,934527,14,786954,false,true⟩) : Reached ⟨972837,819732,0,972843,0,819720,false,true⟩ :=
  let h := advance_block h 9 ⟨935743,787988,0,935745,0,787980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨936927,789012,0,936931,0,789000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨938135,790036,0,938133,2,789978,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨939313,791060,0,939309,6,791028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨940505,792084,0,940503,2,792078,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨941725,793108,0,941721,4,793092,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨942923,794130,2,942925,0,794124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨944115,795156,0,944119,0,795132,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨945303,796180,0,945305,0,796170,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨946499,797202,2,946501,0,797180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨947683,798228,0,947685,0,798210,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨948867,799252,0,948871,0,799230,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨950075,800274,2,950077,0,800244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨400651,801294,22,951287,0,801294,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨952477,802324,0,952473,4,802320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨953675,803348,0,953667,18,803344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨954855,804370,4,954861,2,804280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨956065,805392,6,956067,0,805386,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨957237,806418,2,957239,0,806358,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨403721,807444,0,958429,0,807444,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨959619,808468,0,959625,0,808444,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨960821,809492,0,960813,16,809428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨962043,810516,0,962045,2,810504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨963231,811540,0,963235,32,811536,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨964437,812564,0,964443,0,812544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨965643,813588,0,965649,0,813580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨966829,814610,2,966831,0,814600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨968023,815636,0,968013,34,815616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨969215,816660,0,969217,0,816618,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨408841,817684,0,970415,0,817684,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨971633,818706,2,971635,0,818704,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1600 (h : Reached ⟨972837,819732,0,972843,0,819720,false,true⟩) : Reached ⟨1011129,852498,2,1011127,2,852462,false,true⟩ :=
  let h := advance_block h 9 ⟨974015,820752,6,974017,0,820716,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨975233,821778,2,975237,0,821712,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨976423,822804,0,976425,0,822756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨977603,823828,0,977601,2,823764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨978805,824850,2,978803,2,824820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨979979,825876,0,979983,0,825808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨981175,826900,0,981169,8,826888,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨982373,827922,2,982375,0,827898,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨983565,828948,0,983567,0,828930,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨984755,829972,0,984753,2,829956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨985941,830994,2,985945,0,830970,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨987163,832020,0,987165,0,832000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨988335,833042,2,988339,0,833022,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨989519,834068,0,989517,2,834048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨990727,835090,2,990717,52,835080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨991921,836116,0,991923,0,836100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨993113,837138,4,993115,0,837120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨994301,838164,0,994305,0,838116,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨995499,839188,0,995503,0,839180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨996701,840212,0,996699,2,840204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨997915,841236,0,997917,0,841228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨999117,842260,0,999119,0,842248,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1000299,843284,0,1000305,0,843276,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1001511,844308,0,1001513,0,844278,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1002711,845330,2,1002717,0,845316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1003923,846356,0,1003927,8,846336,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1005103,847380,0,1005105,4,847332,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1006315,848400,6,1006319,0,848394,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1007513,849426,2,1007515,0,849420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1008731,850450,2,1008729,2,850416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1009935,851476,0,1009941,16,851428,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1664 (h : Reached ⟨1011129,852498,2,1011127,2,852462,false,true⟩) : Reached ⟨442633,885268,0,1049415,0,885268,true,true⟩ :=
  let h := advance_block h 9 ⟨1012327,853524,0,1012329,0,853520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1013517,854548,0,1013521,0,854500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1014723,855570,2,1014725,0,855558,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1015927,856596,0,1015929,0,856590,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1017121,857620,0,1017117,4,857616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1018305,858642,2,1018307,0,858568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1019511,859668,0,1019513,0,859650,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1020711,860692,0,1020705,24,860684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1021931,861716,0,1021929,2,861696,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨431369,862740,0,1023123,0,862740,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1024301,863764,0,1024299,2,863760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1025521,864786,2,1025523,0,864780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1026715,865812,0,1026717,0,865788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1027905,866836,0,1027911,0,866796,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1029097,867858,2,1029095,2,867780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1030313,868882,2,1030305,20,868872,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1031491,869904,6,1031493,0,869890,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1032667,870932,0,1032669,0,870904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1033887,871956,0,1033889,0,871944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1035085,872980,0,1035081,6,872968,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1036279,874004,0,1036275,6,874000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1037463,875028,0,1037467,0,875016,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1038663,876050,2,1038667,0,876036,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1039835,877074,2,1039839,0,877062,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1041033,878100,0,1041035,0,878020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1042239,879124,0,1042245,2,879120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1043425,880148,0,1043427,0,880092,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1044639,881172,0,1044641,0,881160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1045847,882192,6,1045849,0,882160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1047017,883218,2,1047015,2,883212,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1048229,884244,0,1048231,0,884238,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1728 (h : Reached ⟨442633,885268,0,1049415,0,885268,true,true⟩) : Reached ⟨1087641,918036,0,1087643,0,918028,false,true⟩ :=
  let h := advance_block h 9 ⟨1050613,886290,2,1050615,0,886260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1051791,887316,0,1051795,4,887256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1052983,888336,6,1052985,0,888330,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1054163,889362,2,1054165,0,889350,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1055357,890386,8,1055361,0,890376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1056561,891410,2,1056567,0,891408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1057751,892436,0,1057749,2,892386,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1058949,893460,0,1058953,0,893436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1060137,894484,0,1060143,4,894468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1061333,895508,0,1061331,2,895500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1062501,896532,0,1062505,0,896500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1063703,897556,0,1063705,0,897540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1064907,898578,2,1064905,2,898576,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1066101,899604,0,1066103,0,899592,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1067289,900628,0,1067291,0,900624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1068501,901650,2,1068505,0,901636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1069709,902676,0,1069705,4,902670,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1070905,903700,0,1070907,0,903676,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1072105,904724,0,1072095,32,904656,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨452873,905748,0,1073287,0,905748,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1074471,906772,0,1074465,14,906756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1075705,907788,54,1075707,0,907776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨454409,908820,0,1076901,0,908820,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨454921,909844,0,1078077,0,909844,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1079261,910866,2,1079265,0,910860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1080485,911886,22,1080493,0,911880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨456457,912916,0,1081677,256,912916,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1082879,913938,2,1082883,0,913920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1084077,914964,0,1084075,2,914934,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1085265,915988,0,1085271,0,915976,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1086463,917010,2,1086465,0,917004,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1792 (h : Reached ⟨1087641,918036,0,1087643,0,918028,false,true⟩) : Reached ⟨475403,950796,54,1125959,0,950796,true,true⟩ :=
  let h := advance_block h 9 ⟨1088857,919056,6,1088855,2,919048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1090015,920084,0,1090011,4,920076,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1091217,921108,0,1091223,2,921084,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1092439,922132,0,1092435,6,922120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1093631,923154,2,1093635,0,923136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1094859,924180,0,1094861,0,924156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1096063,925204,0,1096053,32,925176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1097251,926228,0,1097247,6,926202,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1098431,927252,0,1098433,4,927222,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1099625,928276,0,1099617,16,928272,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1100821,929300,0,1100817,6,929290,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1102017,930324,0,1102019,0,930320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1103227,931348,0,1103229,0,931316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1104415,932370,4,1104417,0,932368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1105633,933396,0,1105625,24,933342,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨467209,934420,0,1106829,2,934420,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1108019,935442,2,1108023,0,935424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1109229,936468,0,1109233,0,936400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1110417,937490,2,1110423,2,937480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1111643,938516,0,1111635,16,938508,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨469769,939540,0,1112855,0,939540,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1114045,940562,2,1114041,6,940560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1115225,941586,2,1115229,2,941580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1116423,942612,0,1116425,0,942604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1117621,943636,0,1117617,6,943626,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1118817,944658,2,1118815,2,944634,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1119989,945684,0,1119991,0,945672,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨473353,946708,0,1121213,0,946708,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1122383,947730,2,1122385,0,947718,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨474379,948750,22,1123563,0,948750,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1124757,949780,0,1124763,0,949716,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1856 (h : Reached ⟨475403,950796,54,1125959,0,950796,true,true⟩) : Reached ⟨1164267,983572,0,1164265,2,983568,false,true⟩ :=
  let h := advance_block h 9 ⟨1127137,951828,0,1127139,0,951816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1128339,952852,0,1128341,0,952848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1129553,953874,2,1129555,0,953856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1130749,954900,0,1130745,6,954876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1131967,955924,0,1131955,64,955896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1133143,956946,2,1133145,0,956920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1134351,957972,0,1134353,0,957936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1135553,958996,0,1135551,2,958990,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1136755,960020,0,1136751,6,959940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨480521,961044,0,1137939,2,961044,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1139115,962066,2,1139119,0,962044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1140305,963090,2,1140307,0,963060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1141513,964110,14,1141515,0,964098,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1142689,965140,0,1142691,0,965136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1143873,966164,0,1143879,0,966138,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1145073,967188,0,1145079,0,967152,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1146249,968212,0,1146251,0,968184,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1147477,969236,0,1147473,4,969228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1148635,970260,0,1148637,0,970242,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1149833,971284,0,1149835,0,971220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1151039,972300,30,1151043,2,972280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1152249,973332,0,1152251,0,973302,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1153437,974350,14,1153439,8,974346,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1154629,975380,0,1154631,0,975360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1155809,976402,2,1155807,2,976396,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1157023,977428,0,1157025,2,977424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1158229,978450,2,1158227,2,978436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1159439,979470,22,1159441,0,979464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨490249,980500,0,1160629,0,980500,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1161835,981524,0,1161825,34,981480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨491273,982548,0,1163055,0,982548,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1920 (h : Reached ⟨1164267,983572,0,1164265,2,983568,false,true⟩) : Reached ⟨1202539,1016340,0,1202541,0,1016320,false,true⟩ :=
  let h := advance_block h 9 ⟨1165463,984594,2,1165465,0,984588,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1166653,985620,0,1166655,0,985596,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1167849,986644,0,1167855,2,986622,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1169043,987660,30,1169047,0,987630,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1170235,988686,22,1170239,0,988684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1171423,989712,6,1171429,0,989700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1172621,990740,0,1172619,2,990724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1173793,991764,0,1173795,0,991756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1175011,992788,0,1175001,32,992760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1176203,993812,0,1176201,2,993798,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨497417,994836,0,1177385,8,994836,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1178597,995860,0,1178599,0,995856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1179795,996882,4,1179805,0,996870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1181031,997908,0,1181033,0,997896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1182207,998930,2,1182209,8,998920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1183421,999954,2,1183425,0,999948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1184629,1000980,0,1184631,0,1000968,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1185829,1002004,0,1185825,4,1002000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1186999,1003026,2,1187001,0,1003020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1188213,1004050,8,1188217,0,1004028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1189411,1005076,0,1189413,0,1005030,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1190603,1006100,0,1190595,22,1006080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1191811,1007120,6,1191807,4,1007104,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1193003,1008148,0,1193001,2,1008144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1194199,1009172,0,1194195,6,1009128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1195391,1010196,0,1195393,0,1010190,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1196579,1011218,4,1196577,2,1011216,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1197773,1012242,2,1197775,0,1012240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1198959,1013268,0,1198961,0,1013260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1200147,1014292,0,1200153,4,1014276,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1201355,1015316,0,1201353,2,1015278,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q1984 (h : Reached ⟨1202539,1016340,0,1202541,0,1016320,false,true⟩) : Reached ⟨1240655,1049106,2,1240659,0,1049040,false,true⟩ :=
  let h := advance_block h 9 ⟨1203715,1017364,0,1203717,0,1017318,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1204907,1018386,32,1204909,0,1018300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1206089,1019410,2,1206081,22,1019394,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1207277,1020436,0,1207279,0,1020432,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1208455,1021458,16,1208457,0,1021420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1209635,1022484,0,1209639,0,1022470,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1210827,1023508,0,1210833,0,1023444,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1212039,1024530,2,1212043,0,1024500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1213245,1025556,0,1213255,0,1025526,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1214455,1026580,0,1214451,4,1026564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1215659,1027602,2,1215661,0,1027554,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1216831,1028628,0,1216833,2,1028622,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1218051,1029652,0,1218053,0,1029642,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1219225,1030674,2,1219227,0,1030644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1220435,1031700,0,1220439,0,1031688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨516361,1032724,0,1221623,8,1032724,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1222805,1033746,2,1222807,0,1033744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1223999,1034770,2,1223985,164,1034764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1225185,1035796,0,1225195,0,1035756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨518411,1036818,4,1226393,0,1036818,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1227575,1037844,0,1227577,0,1037820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1228765,1038868,0,1228767,0,1038864,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1229961,1039890,2,1229963,0,1039884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1231147,1040910,14,1231149,0,1040904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1232347,1041940,0,1232349,16,1041936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1233531,1042962,2,1233533,0,1042938,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1234693,1043988,0,1234695,0,1043982,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1235885,1045008,6,1235893,0,1044996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1237069,1046036,0,1237065,6,1046010,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1238263,1047060,0,1238265,0,1047040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1239469,1048080,6,1239471,0,1047990,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2048 (h : Reached ⟨1240655,1049106,2,1240659,0,1049040,false,true⟩) : Reached ⟨1278903,1081876,0,1278907,0,1081812,false,true⟩ :=
  let h := advance_block h 9 ⟨1241851,1050126,14,1241853,0,1050088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1243035,1051156,0,1243041,0,1051140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1244241,1052178,4,1244243,0,1052170,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨526601,1053204,0,1245427,0,1053204,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1246635,1054228,0,1246647,2,1054194,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨527627,1055250,4,1247839,0,1055250,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨528137,1056276,0,1249045,0,1056276,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1250247,1057298,2,1250253,0,1057264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1251421,1058324,0,1251423,0,1058316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1252607,1059348,0,1252611,0,1059342,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1253781,1060372,0,1253785,0,1060368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1254995,1061396,0,1254993,2,1061388,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1256191,1062418,4,1256193,0,1062408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1257399,1063440,6,1257401,0,1063404,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1258603,1064460,54,1258605,0,1064394,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1259809,1065492,0,1259811,0,1065480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨533257,1066516,0,1261003,0,1066516,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1262179,1067540,0,1262181,0,1067490,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1263387,1068564,0,1263389,0,1068508,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1264555,1069586,2,1264557,0,1069480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1265767,1070610,2,1265769,0,1070604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1266993,1071636,0,1266995,2,1071618,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1268175,1072660,0,1268181,2,1072638,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1269381,1073680,12,1269387,0,1073676,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1270581,1074702,38,1270583,0,1074696,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1271777,1075732,0,1271775,2,1075708,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1272971,1076754,2,1272973,0,1076730,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1274171,1077778,4,1274173,0,1077748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1275329,1078804,0,1275327,2,1078800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1276523,1079826,2,1276525,0,1079800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1277711,1080850,2,1277709,2,1080784,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2112 (h : Reached ⟨1278903,1081876,0,1278907,0,1081812,false,true⟩) : Reached ⟨557321,1114644,0,1317069,0,1114644,true,true⟩ :=
  let h := advance_block h 9 ⟨1280099,1082898,2,1280095,4,1082896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1281285,1083924,0,1281291,0,1083900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1282485,1084948,0,1282491,0,1084930,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1283681,1085970,2,1283685,0,1085964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1284869,1086996,0,1284871,0,1086990,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨544009,1088020,0,1286073,2,1088020,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1287275,1089044,0,1287273,2,1089036,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨545033,1090068,0,1288483,0,1090068,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1289685,1091090,2,1289689,0,1091088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1290871,1092114,2,1290873,0,1092102,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1292045,1093140,0,1292043,2,1093134,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1293231,1094164,0,1293235,0,1094118,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1294429,1095186,2,1294431,0,1095162,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1295613,1096212,0,1295615,8,1096200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1296809,1097236,0,1296807,2,1097178,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1298009,1098258,2,1298011,0,1098244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1299179,1099284,0,1299181,0,1099278,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1300377,1100308,0,1300381,0,1100280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1301583,1101330,2,1301585,0,1101324,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1302767,1102356,0,1302769,0,1102288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1303981,1103380,0,1303977,4,1103376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1305147,1104400,6,1305153,18,1104388,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1306341,1105428,0,1306347,0,1105416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1307543,1106448,6,1307545,0,1106418,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1308725,1107474,2,1308727,2,1107468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1309923,1108500,0,1309917,10,1108476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1311123,1109524,0,1311125,16,1109520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1312313,1110546,2,1312315,8,1110512,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1313499,1111572,0,1313503,0,1111530,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1314693,1112596,0,1314691,2,1112580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1315877,1113620,0,1315875,2,1113600,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2176 (h : Reached ⟨557321,1114644,0,1317069,0,1114644,true,true⟩) : Reached ⟨1355221,1147412,0,1355211,32,1147380,false,true⟩ :=
  let h := advance_block h 9 ⟨1318269,1115668,0,1318273,4,1115658,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1319471,1116692,0,1319469,2,1116688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1320635,1117716,0,1320639,0,1117660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨559369,1118740,0,1321851,0,1118740,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1323071,1119762,2,1323075,0,1119756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨560393,1120788,0,1324267,0,1120788,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1325447,1121810,2,1325451,0,1121790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1326643,1122834,2,1326645,0,1122814,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1327819,1123860,0,1327821,0,1123848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1329019,1124884,0,1329021,0,1124880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1330199,1125908,0,1330197,2,1125900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1331391,1126932,0,1331379,80,1126900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1332585,1127952,6,1332591,0,1127944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1333783,1128978,2,1333781,2,1128930,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1334961,1130004,0,1334963,0,1129990,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1336137,1131028,0,1336143,6,1131018,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1337347,1132052,0,1337343,4,1132040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1338535,1133076,0,1338537,4,1133070,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1339741,1134098,2,1339743,0,1134054,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1340945,1135122,4,1340949,0,1135068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1342137,1136148,0,1342141,0,1136136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1343339,1137168,6,1343343,0,1137156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1344525,1138196,0,1344531,0,1138168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨569609,1139220,0,1345721,0,1139220,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1346897,1140242,2,1346895,2,1140228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1348085,1141266,2,1348089,0,1141224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1349271,1142292,0,1349275,2,1142268,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨571657,1143316,0,1350441,2,1143316,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1351647,1144338,2,1351651,0,1144318,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1352833,1145364,0,1352835,0,1145316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1354029,1146388,0,1354035,0,1146360,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2240 (h : Reached ⟨1355221,1147412,0,1355211,32,1147380,false,true⟩) : Reached ⟨1393389,1180180,0,1393393,0,1180156,false,true⟩ :=
  let h := advance_block h 9 ⟨1356437,1148436,0,1356435,2,1148404,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1357609,1149460,0,1357611,0,1149456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1358805,1150482,2,1358815,0,1150464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨575753,1151508,0,1359999,0,1151508,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1361207,1152532,0,1361205,2,1152456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1362389,1153556,0,1362387,2,1153540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1363585,1154580,0,1363587,0,1154560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1364781,1155604,0,1364783,0,1155600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1365959,1156628,0,1365957,2,1156624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1367171,1157650,2,1367157,144,1157644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1368359,1158674,2,1368357,2,1158654,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨579851,1159698,4,1369551,0,1159698,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨580361,1160724,0,1370743,0,1160724,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1371927,1161748,0,1371929,0,1161744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1373111,1162772,0,1373109,2,1162752,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1374293,1163796,0,1374295,0,1163778,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨582409,1164820,0,1375495,0,1164820,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1376691,1165842,2,1376695,0,1165794,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1377895,1166868,0,1377897,0,1166844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1379119,1167892,0,1379115,6,1167870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1380313,1168916,0,1380309,6,1168884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1381521,1169940,0,1381525,0,1169928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1382701,1170964,0,1382703,0,1170936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1383861,1171986,2,1383863,0,1171980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1385045,1173012,0,1385055,0,1173004,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1386265,1174032,6,1386267,0,1174030,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1387457,1175060,0,1387455,2,1175056,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1388647,1176084,0,1388643,4,1176076,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1389819,1177108,0,1389825,0,1177056,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1391031,1178130,2,1391033,0,1178124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1392199,1179156,0,1392201,0,1179064,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2304 (h : Reached ⟨1393389,1180180,0,1393393,0,1180156,false,true⟩) : Reached ⟨1431553,1212948,0,1431555,0,1212900,false,true⟩ :=
  let h := advance_block h 9 ⟨1394593,1181202,2,1394595,0,1181200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨591113,1182228,0,1395793,0,1182228,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1397001,1183250,2,1397007,0,1183242,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1398215,1184274,2,1398221,0,1184268,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨592649,1185300,0,1399431,0,1185300,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1400623,1186324,0,1400631,0,1186296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1401815,1187348,0,1401807,8208,1187300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1402985,1188372,0,1402989,0,1188354,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1404175,1189392,6,1404179,0,1189390,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1405375,1190420,0,1405371,6,1190416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1406537,1191442,2,1406529,18,1191430,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1407745,1192468,0,1407747,0,1192458,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1408931,1193492,0,1408925,10,1193478,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1410115,1194516,0,1410117,2,1194508,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨597769,1195540,0,1411319,2,1195540,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1412517,1196564,0,1412521,0,1196524,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1413723,1197588,0,1413725,0,1197580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1414879,1198612,0,1414875,6,1198608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1416051,1199634,2,1416055,0,1199608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1417225,1200654,22,1417227,0,1200640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨600841,1201684,0,1418425,0,1201684,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1419599,1202708,0,1419597,2,1202680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1420779,1203732,0,1420785,2,1203700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1421981,1204756,0,1421983,0,1204752,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1423165,1205780,0,1423155,32,1205776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨603401,1206804,0,1424361,2,1206804,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨603913,1207828,0,1425569,0,1207828,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1426779,1208850,2,1426783,0,1208818,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1427977,1209870,14,1427979,0,1209858,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1429149,1210900,0,1429153,0,1210888,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1430343,1211924,0,1430349,0,1211904,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2368 (h : Reached ⟨1431553,1212948,0,1431555,0,1212900,false,true⟩) : Reached ⟨1469743,1245716,0,1469739,6,1245696,false,true⟩ :=
  let h := advance_block h 9 ⟨1432751,1213968,6,1432755,0,1213938,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1433951,1214994,2,1433955,0,1214988,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1435161,1216020,0,1435165,0,1215984,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨608521,1217044,0,1436361,0,1217044,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1437553,1218068,0,1437549,4,1218000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1438731,1219092,0,1438735,0,1219080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1439937,1220116,0,1439941,0,1220064,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1441121,1221138,2,1441125,0,1221132,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1442309,1222164,0,1442311,0,1222158,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1443503,1223188,0,1443501,2,1223176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1444675,1224210,2,1444677,0,1224168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1445877,1225236,0,1445883,0,1225228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1447087,1226260,0,1447083,6,1226200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1448281,1227282,2,1448283,0,1227276,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨614153,1228308,0,1449457,0,1228308,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1450659,1229332,0,1450665,0,1229320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1451849,1230354,2,1451853,0,1230318,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1453045,1231380,0,1453041,4,1231360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1454229,1232404,0,1454233,0,1232364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1455463,1233426,2,1455465,0,1233408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1456641,1234450,4,1456645,0,1234380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1457813,1235476,0,1457817,0,1235464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1459009,1236500,0,1459011,0,1236460,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1460193,1237522,4,1460203,0,1237434,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨619273,1238548,0,1461385,0,1238548,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1462601,1239572,0,1462593,22,1239540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨620297,1240596,0,1463787,2,1240596,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1464983,1241620,0,1464981,2,1241550,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1466195,1242644,0,1466193,2,1242636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨621833,1243668,0,1467393,2,1243668,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1468539,1244692,0,1468541,0,1244670,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2432 (h : Reached ⟨1469743,1245716,0,1469739,6,1245696,false,true⟩) : Reached ⟨1507935,1278480,6,1507937,0,1278424,false,true⟩ :=
  let h := advance_block h 9 ⟨1470907,1246740,0,1470909,0,1246700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨623881,1247764,0,1472109,0,1247764,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1473311,1248786,2,1473313,0,1248780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1474505,1249812,0,1474503,2,1249716,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1475665,1250836,0,1475667,0,1250820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1476851,1251858,2,1476853,0,1251856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1478073,1252884,0,1478077,0,1252788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1479289,1253908,0,1479285,4,1253904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1480469,1254930,2,1480471,0,1254900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1481653,1255956,0,1481655,0,1255948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1482861,1256976,6,1482855,10,1256970,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨629003,1258000,12,1484063,0,1258000,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1485243,1259028,0,1485247,0,1259022,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1486427,1260052,0,1486425,2,1260042,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1487621,1261074,2,1487625,0,1261060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1488801,1262100,0,1488807,0,1262080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1490013,1263120,6,1490017,0,1263114,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1491211,1264148,0,1491207,6,1264108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1492413,1265172,0,1492415,0,1265124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1493607,1266196,0,1493609,0,1266180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1494821,1267220,0,1494819,2,1267200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1495995,1268244,0,1496001,2,1268208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1497201,1269264,6,1497191,32,1269210,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1498369,1270290,2,1498371,0,1270240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨635659,1271310,22,1499555,0,1271310,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1500733,1272340,0,1500735,18,1272300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1501935,1273362,2,1501945,0,1273344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1503129,1274388,0,1503133,0,1274340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1504323,1275410,2,1504327,0,1275400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1505555,1276436,0,1505553,2,1276404,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1506753,1277460,0,1506757,0,1277440,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2496 (h : Reached ⟨1507935,1278480,6,1507937,0,1278424,false,true⟩) : Reached ⟨1545969,1311252,0,1545973,0,1311204,false,true⟩ :=
  let h := advance_block h 9 ⟨1509145,1279508,0,1509141,4,1279476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1510323,1280532,0,1510329,0,1280524,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨640777,1281556,0,1511525,0,1281556,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1512721,1282578,2,1512719,2,1282572,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1513919,1283604,0,1513923,0,1283584,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1515101,1284628,0,1515105,0,1284564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1516281,1285650,2,1516287,0,1285620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1517475,1286676,0,1517477,0,1286608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨643849,1287700,0,1518667,0,1287700,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1519853,1288724,0,1519855,4,1288720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1521039,1289748,0,1521045,0,1289740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1522221,1290772,0,1522215,14,1290768,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1523399,1291796,0,1523397,2,1291788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1524609,1292820,0,1524611,0,1292802,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1525807,1293842,2,1525803,4,1293828,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1526969,1294866,2,1526971,0,1294860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1528165,1295892,0,1528167,0,1295836,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1529347,1296916,0,1529349,0,1296900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1530535,1297940,0,1530531,6,1297920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1531713,1298964,0,1531717,0,1298944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1532881,1299988,0,1532883,2,1299980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1534077,1301010,2,1534083,0,1300962,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1535257,1302036,0,1535253,4,1302030,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1536463,1303060,0,1536459,6,1303032,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1537657,1304084,0,1537653,6,1304070,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1538859,1305108,0,1538861,0,1305096,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1540041,1306130,2,1540047,0,1306110,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1541229,1307156,0,1541233,0,1307124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1542425,1308180,0,1542423,2,1308174,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1543601,1309204,0,1543599,2,1309200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1544771,1310228,0,1544769,2,1310224,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2560 (h : Reached ⟨1545969,1311252,0,1545973,0,1311204,false,true⟩) : Reached ⟨1584067,1344020,0,1584069,0,1344000,false,true⟩ :=
  let h := advance_block h 9 ⟨1547159,1312276,0,1547161,0,1312260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1548371,1313300,0,1548369,2,1313220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1549569,1314324,0,1549575,0,1314258,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1550757,1315348,0,1550763,0,1315324,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1551947,1316372,0,1551935,74,1316334,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1553133,1317396,0,1553135,2,1317360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1554319,1318420,0,1554321,0,1318380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1555509,1319442,2,1555505,4,1319424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1556715,1320468,0,1556721,0,1320456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1557909,1321492,0,1557913,0,1321468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨661259,1322514,4,1559109,0,1322514,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨661769,1323540,0,1560319,0,1323540,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨662281,1324564,0,1561489,0,1324564,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1562659,1325586,2,1562661,0,1325576,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1563847,1326612,0,1563849,0,1326600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1565045,1327636,0,1565043,2,1327590,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1566253,1328660,0,1566243,38,1328628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1567441,1329684,0,1567443,0,1329594,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1568613,1330708,0,1568617,0,1330700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1569791,1331730,2,1569795,0,1331716,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1570995,1332756,0,1571001,0,1332708,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨666889,1333780,0,1572183,0,1333780,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1573375,1334802,2,1573381,0,1334760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1574581,1335828,0,1574577,4,1335798,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1575773,1336850,2,1575771,2,1336830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1576955,1337876,0,1576953,2,1337860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1578145,1338900,0,1578147,0,1338870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1579311,1339924,0,1579315,0,1339896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1580511,1340946,2,1580509,2,1340944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨670987,1341970,4,1581703,0,1341970,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1582867,1342996,0,1582869,0,1342950,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2624 (h : Reached ⟨1584067,1344020,0,1584069,0,1344000,false,true⟩) : Reached ⟨688393,1376788,0,1622145,0,1376788,true,true⟩ :=
  let h := advance_block h 9 ⟨1585251,1345044,0,1585255,0,1345038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1586433,1346068,0,1586439,0,1346040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1587605,1347090,2,1587607,0,1347060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1588807,1348116,0,1588809,0,1348110,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1590017,1349140,0,1590015,2,1349128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1591193,1350164,0,1591185,18,1350160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨675593,1351188,0,1592363,0,1351188,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1593553,1352212,0,1593555,0,1352208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1594741,1353236,0,1594743,0,1353200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1595949,1354260,0,1595955,0,1354236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1597119,1355284,0,1597123,0,1355274,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1598329,1356308,0,1598325,4,1356264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1599499,1357330,4,1599501,0,1357314,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1600677,1358356,0,1600679,0,1358344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1601903,1359380,0,1601901,2,1359364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1603109,1360398,14,1603113,0,1360380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1604323,1361428,0,1604325,0,1361406,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1605503,1362452,0,1605501,2,1362444,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1606691,1363476,0,1606689,2,1363458,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1607893,1364500,0,1607895,0,1364496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1609069,1365524,0,1609065,6,1365504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1610249,1366548,0,1610253,0,1366542,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1611459,1367572,0,1611461,0,1367562,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1612633,1368596,0,1612635,0,1368588,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨684809,1369620,0,1613803,0,1369620,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1614993,1370644,0,1614995,2,1370640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1616191,1371668,0,1616181,52,1371640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1617367,1372690,2,1617363,6,1372680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1618573,1373716,0,1618575,0,1373682,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1619763,1374738,2,1619765,0,1374720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1620945,1375764,0,1620949,0,1375696,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2688 (h : Reached ⟨688393,1376788,0,1622145,0,1376788,true,true⟩) : Reached ⟨704777,1409556,0,1660233,4,1409556,true,true⟩ :=
  let h := advance_block h 9 ⟨1623337,1377810,2,1623339,0,1377780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1624519,1378836,0,1624521,0,1378824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨689929,1379860,0,1625693,2,1379860,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1626905,1380882,2,1626909,2,1380870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨690953,1381908,0,1628121,0,1381908,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1629321,1382932,0,1629315,24,1382928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1630511,1383954,2,1630513,0,1383948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1631685,1384980,0,1631689,0,1384936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1632879,1386004,0,1632883,8,1385964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1634091,1387026,2,1634093,0,1387002,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1635293,1388052,0,1635297,0,1388040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1636489,1389076,0,1636485,6,1389048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1637667,1390098,2,1637665,2,1390096,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨695561,1391124,0,1638829,0,1391124,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1640003,1392144,6,1640007,0,1392132,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1641185,1393170,2,1641187,0,1393140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1642367,1394190,14,1642365,2,1394188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1643553,1395220,0,1643557,0,1395208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1644759,1396242,2,1644763,0,1396224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1645953,1397268,0,1645957,0,1397184,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1647153,1398290,2,1647157,0,1398264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1648327,1399314,2,1648329,0,1399296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1649499,1400340,0,1649503,0,1400260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1650719,1401364,0,1650721,0,1401360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1651895,1402386,2,1651899,0,1402360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1653091,1403412,0,1653093,0,1403400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1654293,1404436,0,1654295,0,1404420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1655499,1405458,2,1655493,8,1405440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1656691,1406484,0,1656693,0,1406464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1657877,1407508,0,1657875,2,1407504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1659053,1408532,0,1659051,2,1408500,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2752 (h : Reached ⟨704777,1409556,0,1660233,4,1409556,true,true⟩) : Reached ⟨1698333,1442324,0,1698339,0,1442310,false,true⟩ :=
  let h := advance_block h 9 ⟨1661411,1410580,0,1661409,2,1410552,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1662603,1411602,2,1662605,0,1411566,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨706313,1412628,0,1663807,0,1412628,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1664963,1413648,6,1664965,0,1413600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1666159,1414674,2,1666161,0,1414644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1667369,1415700,0,1667371,0,1415694,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨708361,1416724,0,1668589,0,1416724,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1669791,1417746,2,1669795,0,1417720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1670979,1418772,0,1670985,0,1418760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1672149,1419796,0,1672151,0,1419760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1673329,1420818,4,1673331,0,1420794,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1674517,1421844,0,1674519,0,1421832,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1675735,1422868,0,1675731,4,1422852,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1676927,1423892,0,1676919,18,1423866,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1678109,1424910,22,1678113,0,1424886,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1679331,1425940,0,1679335,0,1425936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1680515,1426962,2,1680517,0,1426956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1681705,1427982,22,1681709,0,1427976,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1682889,1429012,0,1682891,0,1429008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1684041,1430034,2,1684043,0,1429974,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1685235,1431060,0,1685237,0,1431042,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1686441,1432084,0,1686445,0,1432068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1687625,1433108,0,1687623,2,1433094,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1688811,1434130,4,1688815,0,1434090,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1689985,1435156,0,1689987,0,1435120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1691171,1436178,2,1691173,0,1436176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1692373,1437204,0,1692375,0,1437156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1693559,1438228,0,1693557,2,1438200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1694753,1439250,2,1694755,0,1439200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1695939,1440276,0,1695941,2,1440264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1697121,1441300,0,1697125,0,1441240,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2816 (h : Reached ⟨1698333,1442324,0,1698339,0,1442310,false,true⟩) : Reached ⟨1736343,1475090,2,1736349,0,1475076,false,true⟩ :=
  let h := advance_block h 9 ⟨1699533,1443348,0,1699535,0,1443328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1700721,1444370,2,1700727,20,1444344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1701941,1445394,2,1701943,0,1445334,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1703129,1446420,0,1703131,0,1446414,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨723721,1447444,0,1704295,0,1447444,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1705487,1448466,2,1705491,0,1448440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1706667,1449492,0,1706675,0,1449462,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1707853,1450516,0,1707849,20,1450416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1709053,1451538,2,1709055,0,1451500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1710243,1452564,0,1710247,0,1452444,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1711425,1453588,0,1711431,2,1453572,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1712619,1454610,2,1712625,0,1454586,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨727817,1455636,0,1713789,0,1455636,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1714991,1456660,0,1714989,2,1456626,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1716175,1457684,0,1716177,0,1457680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1717365,1458708,0,1717371,0,1458664,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1718555,1459732,0,1718553,2,1459704,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1719733,1460754,4,1719731,2,1460724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨730889,1461780,0,1720927,0,1461780,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1722117,1462804,0,1722123,0,1462770,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1723289,1463828,0,1723287,2,1463824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1724469,1464852,0,1724471,0,1464738,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1725659,1465876,0,1725657,2,1465848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1726853,1466900,0,1726851,2,1466862,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1728063,1467924,0,1728065,0,1467900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨734473,1468948,0,1729241,0,1468948,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1730417,1469970,2,1730419,0,1469940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1731605,1470996,0,1731607,0,1470984,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1732783,1472020,0,1732785,4,1472010,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1733973,1473044,0,1733979,0,1473024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1735161,1474068,0,1735165,0,1474032,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2880 (h : Reached ⟨1736343,1475090,2,1736349,0,1475076,false,true⟩) : Reached ⟨1774397,1507860,0,1774395,2,1507720,false,true⟩ :=
  let h := advance_block h 9 ⟨1737525,1476114,2,1737531,2,1476108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1738719,1477140,0,1738721,0,1477080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1739933,1478160,6,1739935,0,1478136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1741119,1479188,0,1741123,0,1479156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1742285,1480212,0,1742289,0,1480194,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1743475,1481232,6,1743477,2,1481202,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1744673,1482258,2,1744675,0,1482250,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨741641,1483284,0,1745859,0,1483284,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨742153,1484308,0,1747071,0,1484308,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1748273,1485332,0,1748253,1024,1485328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1749479,1486356,0,1749481,0,1486350,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨743689,1487380,0,1750671,4,1487380,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1751855,1488404,0,1751859,6,1488400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1753071,1489428,0,1753075,0,1489404,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1754247,1490452,0,1754253,0,1490400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1755427,1491476,0,1755429,0,1491468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1756617,1492500,0,1756621,0,1492488,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1757787,1493520,6,1757789,2,1493500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1758985,1494548,0,1758981,4,1494516,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1760147,1495572,0,1760145,2,1495560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1761317,1496594,2,1761315,2,1496568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1762487,1497618,2,1762485,2,1497608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1763671,1498644,0,1763673,0,1498600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1764875,1499664,6,1764879,0,1499620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1766053,1500690,2,1766055,0,1500628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1767247,1501716,0,1767243,4,1501710,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1768437,1502740,0,1768443,6,1502730,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1769635,1503764,0,1769631,4,1503760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1770811,1504788,0,1770813,0,1504768,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1771991,1505812,0,1771989,2,1505808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1773171,1506830,14,1773177,16,1506816,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q2944 (h : Reached ⟨1774397,1507860,0,1774395,2,1507720,false,true⟩) : Reached ⟨1812493,1540626,2,1812495,0,1540620,false,true⟩ :=
  let h := advance_block h 9 ⟨1775581,1508880,6,1775579,2,1508856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1776773,1509908,0,1776765,20,1509876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1777951,1510930,2,1777947,6,1510900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨755977,1511956,0,1779165,0,1511956,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1780357,1512978,2,1780359,0,1512930,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1781549,1514004,0,1781535,236,1513944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1782737,1515028,0,1782739,0,1515024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1783941,1516050,2,1783945,0,1516008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1785123,1517076,0,1785125,0,1517044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1786293,1518100,0,1786297,0,1518090,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1787501,1519124,0,1787499,2,1519120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1788681,1520148,0,1788683,2,1520120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1789839,1521170,2,1789841,0,1521156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1791041,1522194,2,1791045,0,1522170,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1792239,1523220,0,1792241,2,1523208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1793437,1524244,0,1793439,0,1524240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1794609,1525268,0,1794615,0,1525200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1795821,1526292,0,1795825,0,1526280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1796997,1527316,0,1797001,0,1527300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨764171,1528338,4,1798185,0,1528338,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1799399,1529364,0,1799401,0,1529316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1800589,1530388,0,1800591,0,1530354,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨765707,1531404,54,1801775,0,1531404,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1802947,1532430,22,1802951,0,1532420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1804135,1533460,0,1804131,4,1533444,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1805323,1534482,2,1805321,2,1534400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1806537,1535508,0,1806539,0,1535500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1807719,1536532,0,1807725,2,1536522,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1808909,1537556,0,1808911,0,1537548,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨769289,1538580,0,1810125,0,1538580,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1811295,1539604,0,1811301,2,1539594,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3008 (h : Reached ⟨1812493,1540626,2,1812495,0,1540620,false,true⟩) : Reached ⟨1850517,1573396,0,1850519,0,1573390,false,true⟩ :=
  let h := advance_block h 9 ⟨1813671,1541652,0,1813665,8,1541622,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1814865,1542674,2,1814871,0,1542604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1816067,1543698,4,1816059,26,1543620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1817233,1544724,0,1817235,0,1544700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1818403,1545748,0,1818405,0,1545732,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1819579,1546770,2,1819581,0,1546740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1820789,1547796,0,1820791,0,1547790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1821963,1548820,0,1821969,0,1548756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1823151,1549844,0,1823157,2,1549836,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1824351,1550868,0,1824357,0,1550832,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1825565,1551892,0,1825569,0,1551880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1826767,1552916,0,1826769,0,1552908,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨776969,1553940,0,1827961,0,1553940,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1829151,1554960,6,1829153,0,1554954,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1830335,1555986,2,1830339,128,1555980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1831549,1557012,0,1831545,6,1556940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1832743,1558036,0,1832745,0,1558020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1833929,1559060,0,1833927,2,1559040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨780041,1560084,0,1835121,0,1560084,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨780553,1561108,0,1836279,2,1561108,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1837455,1562130,2,1837451,4,1562124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1838625,1563156,0,1838629,0,1563126,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1839801,1564178,2,1839805,0,1564176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1840985,1565204,0,1840983,6,1565164,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1842177,1566222,22,1842175,2,1566180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1843385,1567252,0,1843389,0,1567236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1844579,1568274,2,1844583,0,1568250,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨784649,1569300,0,1845771,0,1569300,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1846959,1570324,0,1846961,0,1570320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1848149,1571348,0,1848147,2,1571344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1849347,1572372,0,1849345,2,1572360,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3072 (h : Reached ⟨1850517,1573396,0,1850519,0,1573390,false,true⟩) : Reached ⟨1888617,1606164,0,1888619,0,1606120,false,true⟩ :=
  let h := advance_block h 9 ⟨1851703,1574418,2,1851705,2,1574412,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1852903,1575442,4,1852905,0,1575420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1854085,1576468,0,1854087,0,1576458,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1855309,1577492,0,1855305,4,1577440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1856509,1578514,4,1856511,0,1578498,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1857685,1579540,0,1857687,4,1579500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1858883,1580564,0,1858875,22,1580550,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨790793,1581588,0,1860073,0,1581588,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1861257,1582610,2,1861263,2,1582584,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1862449,1583636,0,1862445,4,1583608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1863639,1584660,0,1863643,0,1584630,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1864829,1585684,0,1864821,16,1585644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1866039,1586706,2,1866045,0,1586688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨793867,1587726,22,1867245,0,1587726,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1868427,1588756,0,1868431,0,1588722,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1869619,1589780,0,1869615,4,1589776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1870795,1590798,22,1870799,0,1590690,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1871989,1591828,0,1871991,0,1591824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1873175,1592850,2,1873173,2,1592820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1874335,1593876,0,1874337,2,1593870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1875537,1594898,2,1875543,4,1594860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1876735,1595922,2,1876743,2,1595910,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1877919,1596948,0,1877923,0,1596924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1879123,1597972,0,1879119,4,1597920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1880281,1598996,0,1880283,0,1598980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1881501,1600018,4,1881503,2,1600014,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨800521,1601044,0,1882685,2,1601044,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1883867,1602068,0,1883865,2,1602036,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1885051,1603092,0,1885053,0,1603074,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1886247,1604112,6,1886249,0,1604076,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1887429,1605140,0,1887435,4,1605064,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3136 (h : Reached ⟨1888617,1606164,0,1888619,0,1606120,false,true⟩) : Reached ⟨1926669,1638930,2,1926671,0,1638918,false,true⟩ :=
  let h := advance_block h 9 ⟨1889827,1607186,2,1889829,0,1607184,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1891009,1608210,2,1891011,0,1608180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨804619,1609230,22,1892205,0,1609230,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1893399,1610260,0,1893405,0,1610238,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1894585,1611284,0,1894575,36,1611280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨806153,1612308,0,1895769,0,1612308,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1896955,1613328,6,1896961,0,1613316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1898147,1614354,2,1898149,0,1614304,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨807689,1615380,0,1899335,0,1615380,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1900507,1616400,6,1900509,0,1616370,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1901675,1617428,0,1901673,6,1617396,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1902869,1618450,2,1902861,20,1618428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1904053,1619476,0,1904055,0,1619472,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1905237,1620498,2,1905235,2,1620476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1906413,1621524,0,1906415,0,1621506,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1907603,1622548,0,1907601,2,1622544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1908811,1623572,0,1908813,0,1623546,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨812297,1624596,0,1910005,8,1624596,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1911205,1625620,0,1911207,0,1625616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1912377,1626642,2,1912381,0,1626620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1913583,1627668,0,1913587,0,1627662,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1914777,1628692,0,1914781,0,1628670,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1915985,1629716,0,1915977,18,1629680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1917165,1630740,0,1917167,0,1630700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1918365,1631762,2,1918369,0,1631736,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1919537,1632786,2,1919539,0,1632756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1920717,1633812,0,1920721,0,1633800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1921915,1634836,0,1921917,0,1634820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1923081,1635858,4,1923085,0,1635840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1924269,1636884,0,1924271,0,1636860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1925451,1637908,0,1925457,0,1637892,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3200 (h : Reached ⟨1926669,1638930,2,1926671,0,1638918,false,true⟩) : Reached ⟨1964691,1671700,0,1964695,0,1671696,false,true⟩ :=
  let h := advance_block h 9 ⟨1927873,1639956,0,1927875,0,1639950,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1929065,1640980,0,1929063,6,1640970,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1930263,1642000,6,1930257,24,1641990,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1931443,1643028,0,1931445,0,1643010,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1932633,1644050,2,1932637,0,1644028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1933805,1645074,2,1933807,0,1645036,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1934997,1646100,0,1934999,0,1646068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1936173,1647120,6,1936175,0,1647108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1937359,1648148,0,1937361,0,1648140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1938537,1649172,0,1938541,0,1649124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1939743,1650190,14,1939749,10,1650144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1940937,1651220,0,1940943,0,1651182,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1942129,1652240,6,1942131,4,1652196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1943327,1653268,0,1943325,2,1653240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1944517,1654292,0,1944513,4,1654278,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1945717,1655310,22,1945713,6,1655280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨828169,1656340,0,1946913,2,1656340,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1948095,1657362,2,1948105,0,1657350,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1949277,1658388,0,1949279,0,1658382,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1950459,1659412,0,1950465,2,1659384,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1951631,1660436,0,1951635,2,1660384,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1952819,1661460,0,1952817,2,1661454,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1954011,1662484,0,1954015,0,1662480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1955221,1663506,4,1955223,0,1663500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1956399,1664532,0,1956403,0,1664508,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1957571,1665552,6,1957577,0,1665544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1958747,1666578,2,1958755,0,1666564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1959937,1667604,0,1959939,0,1667600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1961127,1668628,0,1961133,6,1668618,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1962331,1669650,2,1962333,0,1669620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1963525,1670676,0,1963527,0,1670656,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3264 (h : Reached ⟨1964691,1671700,0,1964695,0,1671696,false,true⟩) : Reached ⟨852233,1704468,0,2002671,4,1704468,true,true⟩ :=
  let h := advance_block h 9 ⟨1965871,1672722,2,1965873,0,1672700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1967065,1673748,0,1967067,0,1673742,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1968237,1674772,0,1968241,0,1674760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1969413,1675794,2,1969415,0,1675770,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1970593,1676820,0,1970595,0,1676808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1971763,1677844,0,1971765,0,1677840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1972949,1678868,0,1972947,2,1678860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1974129,1679892,0,1974133,0,1679844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨840457,1680916,0,1975299,0,1680916,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1976467,1681938,2,1976471,0,1681936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1977669,1682964,0,1977671,0,1682920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1978859,1683988,0,1978857,2,1683976,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1980059,1685012,0,1980051,16,1684992,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1981249,1686034,4,1981251,0,1685982,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1982435,1687060,0,1982439,2,1687056,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1983641,1688082,2,1983645,0,1688028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨844553,1689108,0,1984835,0,1689108,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1986003,1690130,2,1986007,0,1690080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1987195,1691154,2,1987197,0,1691136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1988401,1692174,14,1988395,8,1692132,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1989561,1693200,6,1989567,0,1693176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1990757,1694220,30,1990761,0,1694214,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1991945,1695246,22,1991951,0,1695240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1993135,1696272,6,1993137,0,1696264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1994317,1697298,2,1994319,0,1697296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1995507,1698324,0,1995509,0,1698320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1996719,1699344,6,1996715,4,1699296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1997927,1700370,2,1997929,0,1700360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1999119,1701396,0,1999125,0,1701380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2000305,1702420,0,2000301,4,1702416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2001477,1703444,0,2001483,18,1703380,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3328 (h : Reached ⟨852233,1704468,0,2002671,4,1704468,true,true⟩) : Reached ⟨2040735,1737236,0,2040739,0,1737228,false,true⟩ :=
  let h := advance_block h 9 ⟨2003855,1705488,6,2003865,0,1705380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2005063,1706516,0,2005053,34,1706484,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2006243,1707538,4,2006241,2,1707522,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2007427,1708560,6,2007429,0,1708520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2008651,1709588,0,2008647,6,1709544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2009825,1710610,2,2009823,2,1710588,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2011005,1711636,0,2011007,8,1711572,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2012201,1712660,0,2012199,2,1712620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2013393,1713684,0,2013397,0,1713680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2014587,1714708,0,2014593,0,1714692,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2015797,1715732,0,2015787,34,1715700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2016983,1716756,0,2016981,2,1716748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2018159,1717780,0,2018157,2,1717758,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2019353,1718804,0,2019345,22,1718788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2020531,1719828,0,2020533,0,1719822,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2021727,1720850,2,2021733,2,1720848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2022919,1721874,2,2022917,2,1721860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2024099,1722900,0,2024097,2,1722880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2025269,1723920,6,2025271,0,1723896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2026451,1724946,2,2026453,8,1724940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2027649,1725972,0,2027653,0,1725948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨863497,1726996,0,2028849,2,1726996,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2030039,1728020,0,2030037,2,1728010,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2031215,1729042,2,2031213,2,1729024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2032395,1730068,0,2032401,0,1730008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2033627,1731090,4,2033629,0,1731070,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2034821,1732116,0,2034813,16,1732110,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2035997,1733140,0,2035995,2,1733040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2037185,1734162,2,2037187,0,1734160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2038353,1735188,0,2038355,0,1735180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2039529,1736212,0,2039533,0,1736208,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3392 (h : Reached ⟨2040735,1737236,0,2040739,0,1737228,false,true⟩) : Reached ⟨2078665,1770004,0,2078667,2,1770000,false,true⟩ :=
  let h := advance_block h 9 ⟨2041901,1738260,0,2041903,0,1738230,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2043105,1739284,0,2043111,2,1739200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2044301,1740306,2,2044303,0,1740300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2045463,1741332,0,2045465,0,1741288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2046653,1742356,0,2046655,0,1742352,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2047847,1743380,0,2047839,16,1743376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2049003,1744404,0,2049009,0,1744380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2050195,1745424,6,2050197,0,1745376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2051393,1746452,0,2051391,2,1746420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2052555,1747476,0,2052561,0,1747452,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨874249,1748500,0,2053743,0,1748500,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2054931,1749524,0,2054937,4,1749480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2056105,1750548,0,2056107,0,1750540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2057307,1751570,2,2057311,0,1751568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2058505,1752596,0,2058507,0,1752576,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2059691,1753620,0,2059693,0,1753596,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2060891,1754644,0,2060889,2,1754640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2062073,1755660,54,2062075,0,1755642,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2063261,1756690,2,2063247,144,1756620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2064471,1757712,6,2064473,0,1757700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2065651,1758740,0,2065647,6,1758708,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2066841,1759764,0,2066843,0,1759758,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2068013,1760788,0,2068011,2,1760730,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2069207,1761812,0,2069205,2,1761798,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2070401,1762836,0,2070399,2,1762830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2071589,1763860,0,2071587,2,1763832,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2072771,1764882,2,2072775,0,1764876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2073949,1765908,0,2073951,0,1765902,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2075129,1766930,2,2075127,2,1766904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2076313,1767956,0,2076315,0,1767948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨884489,1768980,0,2077479,0,1768980,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3456 (h : Reached ⟨2078665,1770004,0,2078667,2,1770000,false,true⟩) : Reached ⟨2116673,1802766,22,2116675,0,1802736,false,true⟩ :=
  let h := advance_block h 9 ⟨2079881,1771028,0,2079879,2,1771020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2081059,1772050,4,2081061,0,1772040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2082233,1773076,0,2082231,2,1773066,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2083433,1774100,0,2083419,160,1774032,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2084601,1775122,4,2084605,0,1775088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2085785,1776148,0,2085783,2,1776124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2086987,1777172,0,2086983,4,1777116,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2088171,1778196,0,2088173,0,1778176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2089373,1779220,0,2089375,0,1779196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2090555,1780242,2,2090557,2,1780240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2091735,1781268,0,2091741,0,1781220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2092929,1782292,0,2092933,0,1782268,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2094119,1783314,2,2094121,0,1783290,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨892169,1784340,0,2095285,0,1784340,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2096467,1785360,10,2096469,0,1785330,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2097659,1786388,0,2097651,16,1786368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2098839,1787412,0,2098835,6,1787400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2100025,1788434,2,2100021,6,1788424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2101229,1789458,4,2101225,4,1789452,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2102407,1790484,0,2102409,0,1790480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2103587,1791504,6,2103591,0,1791456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2104797,1792530,2,2104795,2,1792524,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2105989,1793556,0,2105985,6,1793538,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2107185,1794580,0,2107189,4,1794544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2108359,1795604,0,2108355,6,1795560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2109543,1796628,0,2109547,0,1796616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2110737,1797652,0,2110735,2,1797648,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2111927,1798676,0,2111925,2,1798644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2113097,1799700,0,2113095,2,1799694,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2114285,1800722,4,2114283,6,1800690,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2115485,1801746,2,2115477,26,1801740,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3520 (h : Reached ⟨2116673,1802766,22,2116675,0,1802736,false,true⟩) : Reached ⟨2154651,1835538,2,2154645,26,1835532,false,true⟩ :=
  let h := advance_block h 9 ⟨2117865,1803796,0,2117871,2,1803780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2119043,1804818,2,2119045,0,1804804,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2120223,1805844,0,2120229,0,1805808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2121409,1806868,0,2121411,0,1806844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2122591,1807890,2,2122593,0,1807830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2123771,1808914,4,2123775,0,1808910,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2124949,1809940,0,2124951,0,1809864,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2126139,1810964,0,2126143,0,1810956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2127337,1811988,0,2127339,0,1811928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2128535,1813012,0,2128533,2,1812996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2129731,1814036,0,2129733,0,1813944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2130909,1815060,0,2130913,0,1815028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨908041,1816084,0,2132095,0,1816084,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2133285,1817106,2,2133287,0,1817100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2134461,1818132,0,2134465,0,1818120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨909577,1819156,0,2135631,0,1819156,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2136847,1820178,2,2136845,2,1820140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2138041,1821204,0,2138043,0,1821162,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2139209,1822226,2,2139213,0,1822218,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2140403,1823250,2,2140405,0,1823238,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2141579,1824270,22,2141581,0,1824204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2142791,1825300,0,2142789,2,1825296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2143973,1826324,0,2143965,18,1826298,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2145187,1827348,0,2145189,0,1827280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2146363,1828368,6,2146361,2,1828320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2147549,1829396,0,2147547,2,1829316,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2148729,1830420,0,2148731,0,1830408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2149905,1831444,0,2149911,0,1831404,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2151079,1832466,2,2151081,2,1832440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2152269,1833492,0,2152273,0,1833462,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2153469,1834516,0,2153473,0,1834500,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3584 (h : Reached ⟨2154651,1835538,2,2154645,26,1835532,false,true⟩) : Reached ⟨2192631,1868308,0,2192637,2,1868304,false,true⟩ :=
  let h := advance_block h 9 ⟨2155845,1836564,0,2155851,0,1836522,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2157035,1837588,0,2157039,0,1837584,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2158253,1838612,0,2158255,0,1838604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨919817,1839636,0,2159457,2,1839636,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2160639,1840660,0,2160645,0,1840648,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2161805,1841682,4,2161811,0,1841658,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨921353,1842708,0,2163007,0,1842708,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2164201,1843730,2,2164197,6,1843684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2165369,1844754,2,2165371,0,1844736,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2166543,1845780,0,2166545,0,1845720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2167707,1846804,0,2167713,0,1846794,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2168929,1847828,0,2168925,6,1847808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2170089,1848852,0,2170091,0,1848844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2171281,1849876,0,2171283,0,1849860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2172475,1850900,0,2172471,4,1850896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨925961,1851924,0,2173677,0,1851924,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2174853,1852948,0,2174855,0,1852936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2176025,1853970,2,2176027,0,1853964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨927497,1854996,0,2177225,2,1854996,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2178423,1856020,0,2178429,0,1855998,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2179595,1857042,2,2179597,0,1857024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2180789,1858068,0,2180787,2,1858056,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2181963,1859090,2,2181967,0,1859052,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2183129,1860114,2,2183133,0,1860088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨930571,1861134,22,2184335,0,1861134,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2185509,1862164,0,2185515,4,1862136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2186701,1863188,0,2186697,6,1863156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2187879,1864212,0,2187875,4,1864200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2189075,1865236,0,2189079,0,1865214,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2190263,1866252,54,2190265,18,1866148,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2191461,1867284,0,2191455,8,1867228,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3648 (h : Reached ⟨2192631,1868308,0,2192637,2,1868304,false,true⟩) : Reached ⟨2230567,1901074,4,2230563,4,1901064,false,true⟩ :=
  let h := advance_block h 9 ⟨2193851,1869332,0,2193843,16,1869280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2195019,1870356,0,2195023,0,1870330,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨935689,1871380,0,2196207,0,1871380,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2197377,1872404,0,2197383,0,1872396,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2198559,1873428,0,2198561,0,1873422,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2199715,1874452,0,2199717,0,1874412,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2200907,1875476,0,2200905,2,1875440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2202087,1876500,0,2202089,0,1876488,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2203273,1877524,0,2203275,0,1877520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2204465,1878546,2,2204467,0,1878492,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2205651,1879570,4,2205653,0,1879542,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨940297,1880596,0,2206841,8,1880596,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2208041,1881620,0,2208039,2,1881604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2209223,1882644,0,2209225,0,1882614,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2210453,1883664,6,2210457,0,1883628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2211621,1884690,2,2211625,0,1884684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2212811,1885716,0,2212809,2,1885710,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2213969,1886740,0,2213967,2,1886736,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2215135,1887760,6,2215131,4,1887738,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2216335,1888788,0,2216331,4,1888782,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2217513,1889810,2,2217517,0,1889800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2218685,1890834,2,2218687,0,1890816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨945929,1891860,0,2219863,0,1891860,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2221033,1892880,6,2221037,0,1892832,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2222209,1893908,0,2222211,0,1893900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2223403,1894932,0,2223405,0,1894900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2224589,1895956,0,2224591,0,1895928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2225797,1896978,2,2225795,2,1896966,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨949001,1898004,0,2226981,0,1898004,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2228191,1899028,0,2228193,0,1899024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2229373,1900052,0,2229369,4,1900048,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3712 (h : Reached ⟨2230567,1901074,4,2230563,4,1901064,false,true⟩) : Reached ⟨2268559,1933844,0,2268555,4,1933840,false,true⟩ :=
  let h := advance_block h 9 ⟨2231743,1902100,0,2231745,4,1902090,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2232919,1903122,2,2232921,0,1903110,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨952073,1904148,0,2234121,0,1904148,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2235309,1905170,2,2235311,0,1905168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2236521,1906196,0,2236509,68,1906188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2237687,1907220,0,2237691,0,1907188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2238869,1908240,6,2238871,0,1908204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2240045,1909268,0,2240043,2,1909248,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2241239,1910290,2,2241237,2,1910280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2242415,1911316,0,2242413,2,1911312,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2243593,1912340,0,2243595,0,1912290,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2244785,1913362,2,2244777,20,1913262,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2245973,1914388,0,2245971,2,1914384,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2247157,1915412,0,2247153,4,1915408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2248345,1916436,0,2248347,4,1916424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2249539,1917460,0,2249541,0,1917456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2250695,1918482,2,2250697,0,1918476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2251869,1919508,0,2251873,0,1919472,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2253049,1920532,0,2253045,4,1920520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2254255,1921554,2,2254257,0,1921524,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2255443,1922580,0,2255445,0,1922568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2256649,1923604,0,2256651,0,1923576,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2257847,1924628,0,2257845,2,1924620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2259049,1925652,0,2259045,6,1925610,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2260223,1926672,6,2260225,0,1926660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2261423,1927700,0,2261421,2,1927696,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2262597,1928724,0,2262599,0,1928716,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2263785,1929748,0,2263779,14,1929738,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2264993,1930772,0,2264991,2,1930734,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2266169,1931790,14,2266167,2,1931788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨966409,1932820,0,2267365,0,1932820,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3776 (h : Reached ⟨2268559,1933844,0,2268555,4,1933840,false,true⟩) : Reached ⟨2306485,1966612,0,2306487,0,1966596,false,true⟩ :=
  let h := advance_block h 9 ⟨2269737,1934868,0,2269743,0,1934860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2270947,1935890,4,2270943,6,1935876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2272147,1936914,2,2272149,0,1936876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2273347,1937936,6,2273343,4,1937922,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2274547,1938964,0,2274545,2,1938960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2275741,1939988,0,2275737,6,1939980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2276901,1941012,0,2276903,0,1940982,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2278097,1942036,0,2278089,16,1941996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2279269,1943058,4,2279271,0,1943040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2280445,1944084,0,2280447,0,1944064,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2281623,1945104,6,2281621,2,1945068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2282793,1946132,0,2282795,2,1946112,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2283961,1947156,0,2283963,0,1947120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨974089,1948180,0,2285125,0,1948180,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2286321,1949200,6,2286327,0,1949196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2287515,1950228,0,2287519,0,1950180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2288693,1951248,6,2288695,0,1951236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2289887,1952276,0,2289885,2,1952256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2291077,1953300,0,2291079,0,1953288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2292257,1954320,6,2292261,0,1954300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2293445,1955348,0,2293443,6,1955334,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2294623,1956370,4,2294625,0,1956364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨978697,1957396,0,2295819,0,1957396,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2296987,1958418,2,2296985,2,1958412,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2298191,1959444,0,2298195,0,1959436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2299365,1960468,0,2299371,0,1960440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2300569,1961490,2,2300571,0,1961464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2301773,1962516,0,2301775,0,1962480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨981769,1963540,0,2302949,0,1963540,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2304133,1964564,0,2304135,2,1964548,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2305305,1965588,0,2305309,0,1965580,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3840 (h : Reached ⟨2306485,1966612,0,2306487,0,1966596,false,true⟩) : Reached ⟨2344371,1999380,0,2344375,0,1999368,false,true⟩ :=
  let h := advance_block h 9 ⟨2307681,1967634,2,2307679,2,1967628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨984329,1968660,0,2308877,0,1968660,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2310063,1969684,0,2310065,8,1969636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2311261,1970708,0,2311257,6,1970704,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2312433,1971732,0,2312435,0,1971636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2313593,1972754,2,2313597,0,1972740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2314779,1973778,2,2314775,4,1973712,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2315963,1974798,22,2315965,0,1974780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2317141,1975828,0,2317143,0,1975820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2318321,1976852,0,2318307,130,1976832,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨988937,1977876,0,2319513,0,1977876,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2320677,1978900,0,2320683,0,1978878,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2321845,1979922,2,2321849,0,1979920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2323035,1980948,0,2323047,2,1980940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2324229,1981972,0,2324235,0,1981948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2325393,1982996,0,2325397,0,1982988,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2326581,1984020,0,2326585,0,1983996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2327795,1985040,6,2327799,0,1985038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2328981,1986066,2,2328983,0,1986024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2330155,1987090,2,2330151,6,1987084,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2331315,1988116,0,2331319,0,1988100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2332493,1989138,4,2332495,0,1989136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2333699,1990160,6,2333691,20,1990158,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨995593,1991188,0,2334891,0,1991188,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2336081,1992210,2,2336083,0,1992204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2337277,1993236,0,2337273,4,1993230,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2338441,1994256,6,2338443,0,1994244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2339605,1995282,2,2339613,0,1995270,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2340813,1996308,0,2340815,0,1996296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2342007,1997328,6,2342005,2,1997308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2343191,1998356,0,2343189,2,1998336,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3904 (h : Reached ⟨2344371,1999380,0,2344375,0,1999368,false,true⟩) : Reached ⟨2382289,2032148,0,2382285,4,2032140,false,true⟩ :=
  let h := advance_block h 9 ⟨2345551,2000404,0,2345553,0,2000400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2346703,2001428,0,2346699,4,2001396,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2347901,2002452,0,2347905,0,2002440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2349085,2003472,6,2349089,0,2003442,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2350257,2004498,2,2350265,0,2004492,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2351445,2005524,0,2351449,0,2005500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2352627,2006548,0,2352633,0,2006538,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2353807,2007570,2,2353809,0,2007538,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2354999,2008590,22,2355001,0,2008584,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2356175,2009620,0,2356173,6,2009586,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2357355,2010642,2,2357369,0,2010636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1005833,2011668,0,2358559,0,2011668,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2359757,2012692,0,2359755,2,2012680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2360933,2013714,2,2360935,0,2013702,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2362117,2014740,0,2362119,0,2014720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2363323,2015762,2,2363325,0,2015748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2364515,2016786,2,2364519,0,2016760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2365713,2017812,0,2365715,0,2017800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2366893,2018836,0,2366895,0,2018826,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2368073,2019858,2,2368075,0,2019856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2369265,2020884,0,2369269,0,2020864,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2370445,2021908,0,2370447,0,2021860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2371611,2022930,2,2371613,0,2022888,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1011979,2023950,22,2372811,0,2023950,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2373999,2024976,6,2373995,6,2024970,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2375151,2026002,2,2375153,0,2025996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2376345,2027028,0,2376349,0,2027008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2377533,2028050,2,2377537,0,2028010,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2378715,2029074,2,2378717,0,2029038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2379891,2030100,0,2379893,0,2030088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1015561,2031124,0,2381079,65536,2031124,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q3968 (h : Reached ⟨2382289,2032148,0,2382285,4,2032140,false,true⟩) : Reached ⟨1032457,2064916,0,2420221,0,2064916,true,true⟩ :=
  let h := advance_block h 9 ⟨2383473,2033172,0,2383475,0,2033160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2384657,2034196,0,2384655,2,2034186,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2385817,2035218,2,2385815,2,2035216,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2387025,2036244,0,2387029,0,2036220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2388231,2037268,0,2388225,10,2037244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2389401,2038290,2,2389409,0,2038260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2390621,2039316,0,2390613,16,2039310,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2391795,2040340,0,2391801,2,2040328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2392979,2041360,6,2392977,2,2041330,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2394153,2042388,0,2394159,0,2042364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2395321,2043410,2,2395317,4,2043390,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2396495,2044436,0,2396493,2,2044420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1022729,2045460,0,2397705,0,2045460,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2398909,2046484,0,2398911,0,2046460,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2400097,2047508,0,2400099,2,2047500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2401269,2048532,0,2401273,0,2048490,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2402433,2049556,0,2402439,0,2049516,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2403643,2050578,4,2403647,0,2050564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2404821,2051604,0,2404815,42,2051580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2406011,2052628,0,2406009,2,2052624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2407183,2053650,2,2407185,0,2053620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2408365,2054676,0,2408367,0,2054664,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2409547,2055700,0,2409549,2,2055678,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2410715,2056722,2,2410719,4,2056668,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1028873,2057748,0,2411897,0,2057748,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2413079,2058772,0,2413077,2,2058756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2414287,2059794,2,2414293,0,2059768,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2415465,2060820,0,2415469,0,2060740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2416655,2061842,2,2416659,0,2061840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2417857,2062866,2,2417845,70,2062858,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2419043,2063890,2,2419041,6,2063848,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4032 (h : Reached ⟨1032457,2064916,0,2420221,0,2064916,true,true⟩) : Reached ⟨2458123,2097684,0,2458119,4,2097672,false,true⟩ :=
  let h := advance_block h 9 ⟨2421409,2065938,2,2421405,4,2065924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2422605,2066964,0,2422609,2,2066934,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2423775,2067988,0,2423781,6,2067972,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2424947,2069010,2,2424951,0,2069004,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2426141,2070036,0,2426145,0,2070012,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2427333,2071060,0,2427335,0,2071056,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2428523,2072082,2,2428525,0,2072076,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2429697,2073108,0,2429701,0,2073072,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2430875,2074128,6,2430879,0,2074120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2432053,2075156,0,2432055,0,2075136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2433227,2076178,2,2433225,2,2076156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1038601,2077204,0,2434415,0,2077204,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2435611,2078226,2,2435613,0,2078220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2436799,2079250,2,2436789,50,2079210,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2437961,2080274,2,2437959,2,2080240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2439131,2081300,0,2439129,2,2081260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2440321,2082322,4,2440319,2,2082318,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1041673,2083348,0,2441529,0,2083348,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2442701,2084372,0,2442699,2,2084368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2443875,2085396,0,2443881,0,2085384,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1043209,2086420,0,2445075,6,2086420,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2446273,2087444,0,2446269,4,2087400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2447435,2088468,0,2447439,0,2088450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2448623,2089490,2,2448621,2,2089480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2449819,2090516,0,2449815,6,2090484,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2451001,2091540,0,2451003,0,2091528,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2452191,2092564,0,2452193,0,2092528,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2453399,2093588,0,2453397,2,2093584,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2454589,2094612,0,2454583,8,2094580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2455765,2095632,6,2455767,0,2095560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2456941,2096658,2,2456943,0,2096620,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4096 (h : Reached ⟨2458123,2097684,0,2458119,4,2097672,false,true⟩) : Reached ⟨2496011,2130450,2,2496013,0,2130436,false,true⟩ :=
  let h := advance_block h 9 ⟨2459323,2098708,0,2459319,4,2098680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2460507,2099730,2,2460513,0,2099728,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2461701,2100756,0,2461705,0,2100736,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2462883,2101780,0,2462887,0,2101770,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2464065,2102802,2,2464067,0,2102790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2465275,2103828,0,2465277,0,2103822,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2466443,2104850,2,2466441,2,2104830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2467627,2105874,2,2467629,0,2105800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1053449,2106900,0,2468805,0,2106900,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2469969,2107924,0,2469971,0,2107920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2471165,2108946,2,2471167,0,2108910,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2472351,2109970,4,2472353,0,2109912,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2473543,2110996,0,2473545,0,2110974,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2474705,2112020,0,2474703,2,2112010,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1056521,2113044,0,2475885,0,2113044,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2477065,2114068,0,2477067,0,2114064,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2478251,2115092,0,2478249,2,2115084,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2479427,2116114,2,2479419,18,2116080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2480619,2117140,0,2480623,0,2117136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2481799,2118164,0,2481795,4,2118156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2482977,2119188,0,2482989,2,2119140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2484155,2120212,0,2484159,0,2120196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2485349,2121236,0,2485347,2,2121196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1061129,2122260,0,2486543,0,2122260,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2487751,2123280,6,2487757,0,2123260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2488939,2124306,2,2488941,0,2124244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2490111,2125332,0,2490113,0,2125284,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2491295,2126356,0,2491297,0,2126352,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2492477,2127380,0,2492475,2,2127324,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1064201,2128404,0,2493639,0,2128404,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2494839,2129426,2,2494845,0,2129400,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4160 (h : Reached ⟨2496011,2130450,2,2496013,0,2130436,false,true⟩) : Reached ⟨2533969,2163216,34,2533971,0,2163168,false,true⟩ :=
  let h := advance_block h 9 ⟨2497201,2131476,0,2497203,0,2131468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2498403,2132496,6,2498405,0,2132466,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2499571,2133524,0,2499573,0,2133516,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2500749,2134548,0,2500755,2,2134524,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2501939,2135572,0,2501937,2,2135550,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2503133,2136594,2,2503135,0,2136540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1068811,2137618,4,2504319,0,2137618,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2505523,2138644,0,2505525,0,2138616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2506705,2139668,0,2506707,2,2139648,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2507875,2140692,0,2507877,0,2140684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2509053,2141716,0,2509059,0,2141700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2510243,2142738,2,2510245,0,2142720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2511435,2143764,0,2511437,0,2143740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2512623,2144788,0,2512625,0,2144776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2513817,2145810,2,2513819,0,2145804,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2515005,2146836,0,2515009,0,2146818,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2516181,2147860,0,2516185,0,2147840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2517351,2148882,2,2517353,0,2148868,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2518529,2149908,0,2518527,2,2149900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2519713,2150932,0,2519715,0,2150928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2520889,2151954,2,2520891,0,2151948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2522071,2152980,0,2522073,0,2152950,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2523269,2154000,6,2523271,0,2153958,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2524487,2155028,0,2524485,6,2155000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1078027,2156050,4,2525691,0,2156050,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2526871,2157076,0,2526867,4,2157072,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2528039,2158100,0,2528031,20,2158068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2529215,2159124,0,2529219,2,2159080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2530439,2160148,0,2530437,2,2160144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2531623,2161170,2,2531625,0,2161120,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2532809,2162196,0,2532805,4,2162190,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4224 (h : Reached ⟨2533969,2163216,34,2533971,0,2163168,false,true⟩) : Reached ⟨2571839,2195988,0,2571841,0,2195968,false,true⟩ :=
  let h := advance_block h 9 ⟨2535165,2164242,2,2535169,2,2164190,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2536335,2165268,0,2536339,0,2165256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2537507,2166292,0,2537505,6,2166240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2538701,2167314,2,2538705,0,2167224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2539887,2168340,0,2539889,0,2168310,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2541067,2169360,6,2541069,0,2169342,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2542247,2170386,2,2542249,0,2170356,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2543419,2171412,0,2543415,6,2171370,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2544605,2172434,2,2544603,2,2172408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1086731,2173458,4,2545797,0,2173458,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1087241,2174484,0,2546973,0,2174484,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2548133,2175508,0,2548131,2,2175504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2549339,2176530,2,2549341,0,2176494,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1088777,2177556,0,2550515,0,2177556,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2551685,2178580,0,2551683,2,2178516,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2552885,2179602,2,2552889,0,2179600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2554071,2180628,0,2554073,0,2180604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2555279,2181648,6,2555283,0,2181640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2556449,2182676,0,2556447,2,2182660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2557611,2183700,0,2557617,2,2183688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1092361,2184724,0,2558803,0,2184724,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2559991,2185748,0,2559987,4,2185728,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2561181,2186772,0,2561185,0,2186764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2562369,2187794,2,2562373,0,2187774,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2563561,2188818,2,2563565,0,2188812,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1094921,2189844,0,2564753,0,2189844,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1095433,2190868,0,2565901,0,2190868,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2567089,2191892,0,2567091,0,2191860,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2568293,2192916,0,2568295,0,2192904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1096969,2193940,0,2569475,0,2193940,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2570655,2194962,2,2570659,0,2194920,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4288 (h : Reached ⟨2571839,2195988,0,2571841,0,2195968,false,true⟩) : Reached ⟨2609773,2228754,2,2609775,0,2228720,false,true⟩ :=
  let h := advance_block h 9 ⟨2573033,2197010,2,2573037,0,2196964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2574209,2198034,2,2574213,0,2197980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2575409,2199060,0,2575413,0,2199048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1100041,2200084,0,2576607,2,2200084,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2577803,2201106,2,2577805,0,2201088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2579005,2202130,2,2579001,6,2201952,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1101577,2203156,0,2580163,0,2203156,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2581381,2204180,0,2581377,6,2204140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2582571,2205204,0,2582573,0,2205168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2583771,2206228,0,2583777,0,2206218,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2584947,2207250,2,2584953,0,2207244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2586117,2208276,0,2586121,0,2208270,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2587317,2209298,2,2587321,0,2209236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2588503,2210324,0,2588499,4,2210310,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2589693,2211348,0,2589695,0,2211340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2590857,2212372,0,2590861,0,2212360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2592041,2213396,0,2592039,2,2213380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2593213,2214420,0,2593215,0,2214408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1107721,2215444,0,2594397,4,2215444,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2595603,2216466,2,2595605,2,2216454,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2596789,2217492,0,2596785,4,2217480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2597983,2218516,0,2597985,0,2218512,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2599157,2219538,16,2599159,0,2219524,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2600325,2220564,0,2600343,0,2220544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2601507,2221588,0,2601513,0,2221560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2602699,2222610,2,2602701,0,2222604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2603869,2223636,0,2603871,0,2223600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2605055,2224660,0,2605053,2,2224648,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2606225,2225684,0,2606229,0,2225668,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2607399,2226708,0,2607401,0,2226700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2608581,2227732,0,2608585,0,2227728,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4352 (h : Reached ⟨2609773,2228754,2,2609775,0,2228720,false,true⟩) : Reached ⟨2647695,2261524,0,2647697,0,2261478,false,true⟩ :=
  let h := advance_block h 9 ⟨2610939,2229780,0,2610945,0,2229748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2612127,2230800,6,2612135,0,2230794,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2613317,2231826,2,2613319,0,2231824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2614521,2232850,4,2614527,0,2232840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2615705,2233872,6,2615709,0,2233866,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2616907,2234900,0,2616909,0,2234874,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2618095,2235918,22,2618099,0,2235888,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2619263,2236944,6,2619265,0,2236884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2620443,2237970,2,2620447,0,2237940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2621605,2238996,0,2621607,2,2238948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2622795,2240020,0,2622801,0,2239998,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2623983,2241042,2,2623985,0,2241040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1121033,2242068,0,2625181,0,2242068,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2626347,2243092,0,2626345,2,2243088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2627529,2244114,2,2627527,2,2244102,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2628693,2245140,0,2628695,0,2245104,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2629889,2246164,0,2629891,0,2246160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2631095,2247188,0,2631093,2,2247180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2632293,2248212,0,2632297,0,2248170,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2633503,2249236,0,2633505,0,2249208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2634673,2250260,0,2634675,0,2250256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2635833,2251284,0,2635837,0,2251260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2637029,2252308,0,2637027,2,2252184,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2638193,2253332,0,2638191,2,2253328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2639369,2254356,0,2639371,0,2254350,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2640553,2255370,62,2640555,0,2255358,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2641755,2256402,2,2641763,0,2256364,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1128713,2257428,0,2642939,0,2257428,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2644133,2258450,2,2644131,2,2258436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2645315,2259476,0,2645313,2,2259460,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2646507,2260500,0,2646509,0,2260470,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4416 (h : Reached ⟨2647695,2261524,0,2647697,0,2261478,false,true⟩) : Reached ⟨2685573,2294292,0,2685575,0,2294280,false,true⟩ :=
  let h := advance_block h 9 ⟨2648885,2262546,2,2648887,0,2262544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1131787,2263570,4,2650075,0,2263570,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2651249,2264596,0,2651251,0,2264580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2652457,2265618,2,2652455,2,2265582,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2653615,2266644,0,2653611,4,2266636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2654815,2267668,0,2654811,4,2267656,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2656003,2268692,0,2655999,6,2268628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2657211,2269716,0,2657215,0,2269680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2658393,2270740,0,2658397,0,2270730,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2659587,2271764,0,2659593,0,2271750,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1136393,2272788,0,2660763,0,2272788,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2661935,2273812,0,2661939,2,2273796,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2663111,2274836,0,2663109,2,2274816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2664301,2275860,0,2664303,0,2275834,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2665519,2276884,0,2665521,0,2276880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2666681,2277908,0,2666685,0,2277840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2667841,2278932,0,2667843,0,2278924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2669025,2279956,0,2669031,2,2279920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2670203,2280978,2,2670205,0,2280972,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2671361,2282002,2,2671359,2,2281984,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2672545,2283028,0,2672541,6,2283016,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2673719,2284050,2,2673723,0,2284044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2674893,2285076,0,2674895,2,2285020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1143049,2286100,0,2676101,0,2286100,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2677287,2287120,6,2677293,2,2287104,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2678461,2288148,0,2678463,0,2288124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2679657,2289172,0,2679651,28,2289144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2680843,2290196,0,2680839,6,2290182,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1145611,2291214,22,2682023,0,2291214,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2683199,2292240,6,2683203,0,2292192,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2684387,2293268,0,2684385,2,2293164,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4480 (h : Reached ⟨2685573,2294292,0,2685575,0,2294280,false,true⟩) : Reached ⟨2723513,2327058,2,2723515,0,2327044,false,true⟩ :=
  let h := advance_block h 9 ⟨2686743,2295316,0,2686747,0,2295280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2687947,2296338,2,2687949,0,2296332,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1148681,2297364,0,2689127,8,2297364,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1149193,2298388,0,2690335,0,2298388,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2691521,2299412,0,2691513,16,2299380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2692691,2300436,0,2692689,2,2300430,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1150729,2301460,0,2693877,0,2301460,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2695075,2302482,2,2695079,0,2302476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2696259,2303508,0,2696261,0,2303502,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2697433,2304528,6,2697435,0,2304468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2698633,2305556,0,2698635,0,2305548,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2699821,2306580,0,2699823,0,2306556,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2701011,2307604,0,2701015,0,2307600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2702191,2308628,0,2702187,6,2308620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2703349,2309652,0,2703345,4,2309644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2704525,2310672,6,2704527,0,2310636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2705735,2311700,0,2705737,0,2311680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2706915,2312724,0,2706917,0,2312688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1156873,2313748,0,2708107,0,2313748,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2709305,2314770,2,2709307,0,2314764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2710489,2315796,0,2710491,0,2315748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2711659,2316820,0,2711661,0,2316816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2712853,2317842,2,2712855,0,2317770,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2714045,2318866,2,2714043,2,2318856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2715207,2319892,0,2715213,0,2319840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2716405,2320914,2,2716407,0,2320900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2717601,2321940,0,2717605,0,2321898,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2718797,2322964,0,2718795,2,2322960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2719999,2323986,2,2720001,0,2323980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2721171,2325012,0,2721175,0,2325004,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1163017,2326036,0,2722327,0,2326036,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4544 (h : Reached ⟨2723513,2327058,2,2723515,0,2327044,false,true⟩) : Reached ⟨2761321,2359828,0,2761323,0,2359812,false,true⟩ :=
  let h := advance_block h 9 ⟨2724707,2328084,0,2724705,2,2328060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2725869,2329108,0,2725873,0,2329068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2727035,2330130,2,2727039,0,2330116,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2728203,2331156,0,2728205,8,2331060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1166089,2332180,0,2729401,0,2332180,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2730561,2333202,2,2730563,0,2333196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2731767,2334228,0,2731769,0,2334168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2732949,2335252,0,2732955,2,2335248,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2734127,2336276,0,2734125,2,2336268,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2735301,2337300,0,2735305,0,2337280,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2736465,2338324,0,2736469,0,2338296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2737631,2339346,2,2737633,0,2339340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2738825,2340366,22,2738829,0,2340344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2740013,2341396,0,2740011,2,2341368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2741197,2342418,2,2741199,0,2342412,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2742397,2343444,0,2742399,0,2343440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2743595,2344468,0,2743597,0,2344464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2744781,2345490,2,2744787,0,2345428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2745947,2346516,0,2745945,2,2346472,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2747123,2347536,18,2747125,0,2347500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2748325,2348562,2,2748327,0,2348544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1174793,2349588,0,2749491,0,2349588,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2750655,2350608,6,2750659,0,2350596,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2751851,2351636,0,2751849,2,2351622,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2753037,2352658,4,2753043,0,2352648,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2754207,2353684,0,2754213,0,2353652,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2755383,2354706,2,2755385,0,2354660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2756573,2355730,2,2756553,1154,2355714,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2757755,2356756,0,2757753,2,2356752,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2758931,2357780,0,2758923,22,2357772,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1179403,2358798,22,2760127,0,2358798,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4608 (h : Reached ⟨2761321,2359828,0,2761323,0,2359812,false,true⟩) : Reached ⟨2799167,2392590,22,2799169,0,2392572,false,true⟩ :=
  let h := advance_block h 9 ⟨2762519,2360852,0,2762515,4,2360848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1180937,2361876,0,2763705,2,2361876,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2764869,2362900,0,2764875,0,2362880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2766063,2363922,2,2766065,0,2363856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2767251,2364948,0,2767255,0,2364928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2768441,2365972,0,2768439,2,2365930,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2769641,2366994,2,2769637,4,2366952,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2770777,2368020,0,2770779,0,2368008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2771979,2369044,0,2771985,0,2369016,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2773163,2370068,0,2773161,2,2370030,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2774349,2371092,0,2774351,0,2371038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2775533,2372116,0,2775535,0,2372112,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2776693,2373140,0,2776689,6,2373084,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2777889,2374164,0,2777891,0,2374098,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2779067,2375184,6,2779071,0,2375176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2780257,2376212,0,2780253,4,2376148,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2781431,2377236,0,2781435,0,2377228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2782599,2378260,0,2782605,2,2378250,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2783795,2379282,2,2783797,0,2379276,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2784993,2380308,0,2784991,2,2380296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2786169,2381332,0,2786173,0,2381292,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2787363,2382356,0,2787369,0,2382318,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2788539,2383380,0,2788541,0,2383360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1192201,2384404,0,2789705,0,2384404,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2790863,2385426,2,2790865,0,2385400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2792063,2386450,8,2792059,4,2386416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1193737,2387476,0,2793259,0,2387476,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2794437,2388498,2,2794435,2,2388480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2795619,2389524,0,2795625,0,2389512,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2796775,2390548,0,2796777,0,2390496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2797957,2391570,2,2797959,0,2391540,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4672 (h : Reached ⟨2799167,2392590,22,2799169,0,2392572,false,true⟩) : Reached ⟨2837185,2425364,0,2837191,0,2425356,false,true⟩ :=
  let h := advance_block h 9 ⟨1196809,2393620,0,2800363,0,2393620,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2801545,2394644,0,2801535,38,2394616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2802719,2395668,0,2802721,0,2395660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2803929,2396692,0,2803933,0,2396688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2805123,2397714,2,2805125,0,2397708,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1199369,2398740,0,2806309,0,2398740,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2807469,2399764,0,2807471,0,2399760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2808665,2400788,0,2808657,18,2400776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2809879,2401812,0,2809875,6,2401780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2811055,2402836,0,2811061,0,2402760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2812265,2403860,0,2812257,18,2403840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2813461,2404884,0,2813463,0,2404876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2814645,2405908,0,2814649,0,2405880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2815823,2406932,0,2815821,2,2406924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2816999,2407950,22,2817001,0,2407938,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2818191,2408980,0,2818197,0,2408950,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2819373,2410004,0,2819379,0,2409960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1205513,2411028,0,2820577,0,2411028,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2821763,2412050,2,2821761,2,2412036,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2822969,2413076,0,2822973,0,2413060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2824147,2414100,0,2824149,0,2414082,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2825325,2415124,0,2825327,0,2415076,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2826503,2416146,2,2826505,0,2416140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2827661,2417172,0,2827663,0,2417148,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2828819,2418196,0,2828823,0,2418168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2830021,2419220,0,2830023,0,2419176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2831205,2420244,0,2831207,0,2420208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2832393,2421268,0,2832399,0,2421258,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2833607,2422290,2,2833611,0,2422284,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2834821,2423316,0,2834823,0,2423310,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2835991,2424340,0,2835987,22,2424300,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4736 (h : Reached ⟨2837185,2425364,0,2837191,0,2425356,false,true⟩) : Reached ⟨2875009,2458132,0,2875005,4,2458048,false,true⟩ :=
  let h := advance_block h 9 ⟨2838385,2426388,0,2838381,6,2426376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2839557,2427410,2,2839563,2,2427342,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2840743,2428434,2,2840745,0,2428390,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1214729,2429460,0,2841919,0,2429460,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2843115,2430484,0,2843121,0,2430480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2844301,2431508,0,2844297,6,2431488,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2845455,2432532,0,2845459,0,2432500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2846615,2433556,0,2846623,0,2433552,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2847823,2434578,4,2847825,0,2434536,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2849025,2435604,0,2849031,0,2435538,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2850209,2436628,0,2850207,2,2436624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2851381,2437652,0,2851383,0,2437638,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2852561,2438676,0,2852559,2,2438622,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1219849,2439700,0,2853741,2,2439700,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2854925,2440722,2,2854929,2,2440704,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2856117,2441748,0,2856123,0,2441680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2857269,2442772,0,2857273,0,2442762,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2858465,2443794,2,2858463,2,2443728,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1222409,2444820,0,2859633,0,2444820,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2860823,2445844,0,2860821,2,2445828,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2862005,2446868,0,2862003,2,2446830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2863179,2447892,0,2863185,0,2447884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2864373,2448916,0,2864375,0,2448880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2865551,2449940,0,2865549,2,2449936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2866749,2450964,0,2866755,2,2450920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2867937,2451988,0,2867939,8,2451960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2869111,2453010,2,2869113,0,2453004,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2870271,2454036,0,2870275,0,2453988,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2871453,2455060,0,2871459,0,2454996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2872635,2456082,2,2872637,0,2456044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2873835,2457108,0,2873841,2,2457096,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4800 (h : Reached ⟨2875009,2458132,0,2875005,4,2458048,false,true⟩) : Reached ⟨1245449,2490900,0,2912813,0,2490900,true,true⟩ :=
  let h := advance_block h 9 ⟨2876169,2459154,2,2876167,2,2459124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2877361,2460180,0,2877357,4,2460144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2878519,2461204,0,2878521,0,2461200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2879695,2462226,2,2879697,4,2462196,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2880891,2463250,4,2880897,0,2463228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2882065,2464272,6,2882069,0,2464180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2883261,2465298,4,2883263,0,2465232,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2884425,2466324,0,2884431,0,2466282,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2885625,2467348,0,2885629,0,2467302,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1234187,2468370,4,2886813,0,2468370,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2887995,2469390,22,2887991,4,2469376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2889173,2470418,2,2889165,22,2470380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2890353,2471444,0,2890359,0,2471424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2891551,2472468,0,2891553,0,2472462,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2892709,2473492,0,2892705,6,2473488,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2893901,2474514,2,2893903,0,2474508,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2895081,2475540,0,2895087,0,2475522,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2896259,2476562,2,2896251,16,2476548,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2897443,2477586,2,2897445,0,2477580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2898591,2478612,0,2898595,0,2478564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2899795,2479632,6,2899797,0,2479620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2900991,2480658,4,2900993,0,2480640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2902163,2481678,22,2902165,0,2481660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2903343,2482708,0,2903347,0,2482704,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2904539,2483732,0,2904525,130,2483650,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2905723,2484756,0,2905725,0,2484724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1242889,2485780,0,2906907,0,2485780,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2908097,2486804,0,2908095,2,2486788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2909277,2487828,0,2909283,2,2487780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2910459,2488852,0,2910465,6,2488848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2911645,2489874,2,2911647,0,2489844,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4864 (h : Reached ⟨1245449,2490900,0,2912813,0,2490900,true,true⟩) : Reached ⟨2950627,2523668,0,2950623,6,2523660,false,true⟩ :=
  let h := advance_block h 9 ⟨2913989,2491924,0,2913991,0,2491920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2915163,2492946,2,2915165,0,2492940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2916357,2493972,0,2916355,2,2493928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2917527,2494996,0,2917537,0,2494956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1248011,2496018,4,2918725,0,2496018,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2919915,2497044,0,2919917,0,2497008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1249033,2498068,0,2921105,0,2498068,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2922281,2499090,2,2922283,0,2499060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1250057,2500116,0,2923487,0,2500116,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2924659,2501140,0,2924661,0,2501100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2925845,2502162,2,2925849,0,2502144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2927025,2503188,0,2927031,0,2503168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2928189,2504212,0,2928191,0,2504208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2929359,2505236,0,2929365,0,2505216,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2930565,2506260,0,2930567,0,2506224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2931735,2507284,0,2931741,0,2507256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2932921,2508306,2,2932923,0,2508300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1254667,2509330,4,2934081,6,2509330,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2935271,2510356,0,2935269,2,2510334,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2936463,2511378,2,2936461,2,2511366,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1256201,2512404,0,2937657,2,2512404,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2938851,2513428,0,2938857,0,2513424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2940037,2514450,2,2940039,0,2514420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2941195,2515476,0,2941197,128,2515440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2942371,2516500,0,2942373,0,2516484,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2943529,2517524,0,2943525,4,2517508,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2944725,2518548,0,2944731,0,2518500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2945897,2519572,0,2945895,2,2519550,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2947079,2520596,0,2947077,2,2520588,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2948247,2521620,0,2948249,0,2521600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2949449,2522644,0,2949447,2,2522640,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4928 (h : Reached ⟨2950627,2523668,0,2950623,6,2523660,false,true⟩) : Reached ⟨1278217,2556436,0,2988487,0,2556436,true,true⟩ :=
  let h := advance_block h 9 ⟨2951829,2524690,4,2951835,2,2524644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2953019,2525716,0,2953023,0,2525700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2954181,2526738,4,2954185,0,2526690,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2955357,2527764,0,2955359,0,2527728,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2956535,2528788,0,2956533,2,2528776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2957693,2529810,2,2957695,0,2529804,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2958871,2530836,0,2958873,0,2530788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2960057,2531860,0,2960055,2,2531840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2961247,2532882,2,2961249,0,2532864,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2962443,2533908,0,2962447,0,2533902,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2963631,2534932,0,2963635,0,2534928,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2964805,2535954,2,2964807,0,2535918,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2966013,2536978,4,2966015,0,2536956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2967179,2538004,0,2967181,0,2538000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2968375,2539026,2,2968377,2,2538996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2969557,2540050,2,2969559,0,2540028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1270537,2541076,0,2970755,0,2541076,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2971919,2542100,0,2971917,2,2542090,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1271561,2543124,0,2973107,0,2543124,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2974267,2544148,0,2974269,0,2544144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2975467,2545170,2,2975469,0,2545156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2976633,2546196,0,2976637,0,2546172,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2977819,2547220,0,2977813,8,2547216,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2978987,2548242,2,2978989,0,2548224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2980195,2549268,0,2980191,4,2549262,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2981379,2550292,0,2981381,16,2550268,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2982561,2551314,2,2982565,0,2551288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1276169,2552340,0,2983765,0,2552340,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2984945,2553362,2,2984949,0,2553360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2986141,2554388,0,2986135,12,2554296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2987319,2555412,0,2987321,0,2555400,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q4992 (h : Reached ⟨1278217,2556436,0,2988487,0,2556436,true,true⟩) : Reached ⟨3026309,2589204,0,3026311,0,2589192,false,true⟩ :=
  let h := advance_block h 9 ⟨2989663,2557460,0,2989665,0,2557440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2990825,2558484,0,2990823,2,2558424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2992015,2559508,0,2992017,0,2559504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1280267,2560530,4,2993209,0,2560530,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2994381,2561556,0,2994385,0,2561536,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2995567,2562580,0,2995569,0,2562564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2996755,2563602,2,2996757,0,2563600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2997953,2564622,22,2997955,0,2564592,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨2999139,2565652,0,2999145,2,2565636,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3000321,2566674,2,3000323,0,2566668,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3001497,2567698,4,3001503,0,2567680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3002685,2568724,0,3002691,0,2568678,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3003889,2569746,2,3003891,0,2569722,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3005069,2570770,2,3005061,20,2570764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3006231,2571796,0,3006237,4,2571780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3007427,2572818,2,3007425,2,2572794,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3008607,2573844,0,3008609,0,2573760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3009783,2574868,0,3009787,0,2574858,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1287947,2575890,4,3010961,0,2575890,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3012165,2576916,0,3012171,2,2576880,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3013353,2577940,0,3013359,2,2577930,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3014525,2578964,0,3014523,2,2578920,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3015703,2579988,0,3015705,0,2579944,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3016871,2581012,0,3016875,0,2581008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3018065,2582036,0,3018063,2,2582020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3019215,2583060,0,3019219,0,2583048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3020407,2584080,6,3020409,0,2584050,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3021593,2585106,2,3021595,0,2585100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3022761,2586132,0,3022765,0,2586060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3023943,2587156,0,3023945,0,2587116,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3025127,2588180,0,3025125,2,2588172,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5056 (h : Reached ⟨3026309,2589204,0,3026311,0,2589192,false,true⟩) : Reached ⟨3064073,2621972,0,3064071,2,2621928,false,true⟩ :=
  let h := advance_block h 9 ⟨3027511,2590224,6,3027513,0,2590220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3028693,2591250,2,3028695,0,2591236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1296137,2592276,0,3029845,4,2592276,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3031037,2593300,0,3031039,0,2593296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3032217,2594322,2,3032215,2,2594310,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3033393,2595348,0,3033397,0,2595340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3034587,2596370,2,3034589,0,2596342,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3035749,2597394,2,3035751,0,2597308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3036913,2598420,0,3036915,0,2598416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3038107,2599444,0,3038109,0,2599440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3039287,2600468,0,3039285,2,2600400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3040457,2601492,0,3040455,2,2601456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3041639,2602516,0,3041641,0,2602512,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3042827,2603538,4,3042831,0,2603524,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3044039,2604564,0,3044041,0,2604558,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3045213,2605588,0,3045217,0,2605572,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3046373,2606610,2,3046377,0,2606596,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3047575,2607630,14,3047577,0,2607606,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3048745,2608660,0,3048747,0,2608644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3049913,2609682,2,3049915,0,2609676,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3051107,2610708,0,3051105,2,2610612,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3052265,2611728,6,3052269,0,2611648,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3053465,2612754,2,3053471,0,2612748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3054649,2613780,0,3054651,0,2613774,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3055817,2614804,0,3055815,2,2614788,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3056997,2615826,2,3057001,0,2615814,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3058155,2616852,0,3058165,0,2616844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3059363,2617872,6,3059365,0,2617840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3060539,2618900,0,3060537,2,2618844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1309961,2619924,0,3061729,0,2619924,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3062911,2620948,0,3062913,0,2620944,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5120 (h : Reached ⟨3064073,2621972,0,3064071,2,2621928,false,true⟩) : Reached ⟨3101923,2654740,0,3101925,0,2654730,false,true⟩ :=
  let h := advance_block h 9 ⟨3065217,2622996,0,3065223,0,2622984,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3066411,2624018,2,3066405,14,2624000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3067595,2625044,0,3067593,2,2625036,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3068781,2626068,0,3068783,0,2625936,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3069979,2627090,2,3069981,0,2626932,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3071171,2628114,2,3071173,0,2628088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1314569,2629140,0,3072365,0,2629140,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3073531,2630164,0,3073525,8,2630160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3074755,2631186,2,3074757,0,2631174,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3075937,2632210,2,3075933,6,2632200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3077129,2633236,0,3077127,2,2633202,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3078313,2634260,0,3078309,4,2634240,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3079495,2635284,0,3079497,0,2635260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3080667,2636308,0,3080673,2,2636296,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3081881,2637330,2,3081883,0,2637328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3083045,2638350,22,3083047,0,2638336,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3084213,2639380,0,3084215,0,2639370,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3085405,2640402,2,3085407,0,2640396,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3086585,2641428,0,3086587,0,2641336,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3087779,2642452,0,3087777,2,2642436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3088981,2643476,0,3088983,2,2643450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3090169,2644500,0,3090171,0,2644452,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3091351,2645524,0,3091353,0,2645496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3092541,2646546,16,3092543,0,2646504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3093727,2647572,0,3093725,2,2647560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3094899,2648596,0,3094903,0,2648520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3096085,2649618,2,3096079,8,2649568,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3097275,2650644,0,3097277,0,2650620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3098425,2651664,6,3098427,0,2651602,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3099619,2652690,2,3099621,0,2652684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3100757,2653716,0,3100755,2,2653680,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5184 (h : Reached ⟨3101923,2654740,0,3101925,0,2654730,false,true⟩) : Reached ⟨3139801,2687508,0,3139803,0,2687496,false,true⟩ :=
  let h := advance_block h 9 ⟨3103135,2655762,4,3103139,0,2655756,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3104311,2656788,0,3104313,0,2656770,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3105505,2657808,6,3105509,0,2657796,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3106691,2658836,0,3106689,2,2658816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3107865,2659860,0,3107867,0,2659816,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3109057,2660880,6,3109061,0,2660848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3110243,2661906,2,3110245,0,2661882,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3111443,2662930,4,3111441,2,2662884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3112597,2663956,0,3112599,0,2663934,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3113773,2664980,0,3113775,0,2664960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3114961,2666004,0,3114963,0,2665992,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3116151,2667028,0,3116155,0,2667024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3117341,2668052,0,3117345,0,2667996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1334537,2669076,0,3118535,16,2669076,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3119725,2670100,0,3119727,0,2670080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3120911,2671122,2,3120913,0,2671110,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3122085,2672148,0,3122089,0,2672116,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3123275,2673172,0,3123279,0,2673156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3124459,2674194,2,3124457,2,2674188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3125617,2675220,0,3125619,0,2675208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3126799,2676240,6,3126801,0,2676220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3127989,2677268,0,3127995,0,2677176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1339147,2678290,4,3129173,0,2678290,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3130357,2679316,0,3130359,0,2679288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3131569,2680340,0,3131571,0,2680314,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3132719,2681364,0,3132721,0,2681358,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3133907,2682384,6,3133911,0,2682372,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3135093,2683410,2,3135095,4,2683404,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3136265,2684430,14,3136263,2,2684428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3137427,2685460,0,3137433,0,2685450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3138611,2686482,2,3138613,0,2686468,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5248 (h : Reached ⟨3139801,2687508,0,3139803,0,2687496,false,true⟩) : Reached ⟨3177643,2720276,0,3177633,34,2720208,false,true⟩ :=
  let h := advance_block h 9 ⟨3140967,2688530,2,3140971,0,2688456,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3142141,2689556,0,3142137,4,2689536,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3143343,2690580,0,3143345,0,2690556,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3144501,2691604,0,3144505,0,2691570,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3145697,2692628,0,3145695,2,2692624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3146877,2693652,0,3146881,0,2693544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1347337,2694676,0,3148055,0,2694676,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3149237,2695698,4,3149239,0,2695632,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3150423,2696724,0,3150427,0,2696712,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1348873,2697748,0,3151603,32,2697748,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3152807,2698770,2,3152809,0,2698744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3154007,2699796,0,3154005,2,2699790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3155183,2700820,0,3155181,2,2700808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3156365,2701842,2,3156367,0,2701818,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3157563,2702868,0,3157567,0,2702848,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3158723,2703888,6,3158725,0,2703840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3159899,2704914,2,3159901,0,2704896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1352969,2705940,0,3161079,0,2705940,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3162225,2706964,0,3162229,0,2706960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3163403,2707988,0,3163401,2,2707968,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3164603,2709012,0,3164605,0,2709004,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3165807,2710036,0,3165811,0,2709972,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3167019,2711058,2,3167021,0,2711028,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3168187,2712084,0,3168189,0,2712076,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3169355,2713108,0,3169353,18,2713096,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3170539,2714130,2,3170541,0,2714128,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3171725,2715154,2,3171723,6,2715138,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3172941,2716180,0,3172945,0,2716176,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3174105,2717202,4,3174115,2,2717124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3175289,2718226,2,3175287,6,2718192,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3176457,2719252,0,3176461,0,2719240,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5312 (h : Reached ⟨3177643,2720276,0,3177633,34,2720208,false,true⟩) : Reached ⟨3215553,2753044,0,3215555,2,2753028,false,true⟩ :=
  let h := advance_block h 9 ⟨3178815,2721300,0,3178819,0,2721270,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3179973,2722322,2,3179975,8,2722308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3181165,2723348,0,3181161,4,2723256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3182343,2724372,0,3182347,0,2724360,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3183543,2725394,2,3183545,0,2725380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3184739,2726418,2,3184741,0,2726410,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3185923,2727444,0,3185919,4,2727436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3187105,2728468,0,3187107,0,2728440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3188275,2729490,2,3188277,0,2729464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3189483,2730516,0,3189485,0,2730504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3190667,2731540,0,3190665,2,2731518,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3191845,2732562,4,3191851,0,2732560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1366793,2733588,0,3193035,0,2733588,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3194217,2734612,0,3194221,0,2734600,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3195395,2735634,2,3195399,0,2735580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1368329,2736660,0,3196583,0,2736660,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1368841,2737684,0,3197763,0,2737684,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3198957,2738706,4,3198955,2,2738680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3200151,2739732,0,3200145,10,2739720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3201343,2740756,0,3201345,0,2740752,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3202561,2741780,0,3202557,6,2741724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3203745,2742802,4,3203739,8,2742792,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1371913,2743828,0,3204903,0,2743828,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3206069,2744852,0,3206065,4,2744844,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3207275,2745874,2,3207273,2,2745864,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3208449,2746900,0,3208443,10,2746884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3209643,2747924,0,3209649,2,2747910,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3210839,2748948,0,3210837,2,2748942,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3212033,2749968,6,3212035,0,2749964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3213203,2750996,0,3213201,2,2750964,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1376009,2752020,0,3214363,0,2752020,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5376 (h : Reached ⟨3215553,2753044,0,3215555,2,2753028,false,true⟩) : Reached ⟨3253389,2785812,0,3253393,0,2785800,false,true⟩ :=
  let h := advance_block h 9 ⟨3216761,2754066,2,3216763,0,2754060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3217947,2755092,0,3217935,88,2755068,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3219115,2756116,0,3219119,0,2756112,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3220291,2757138,2,3220293,0,2757132,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3221479,2758164,0,3221481,0,2758140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3222651,2759188,0,3222655,0,2759160,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3223845,2760210,2,3223843,2,2760168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3225023,2761234,2,3225021,2,2761220,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3226205,2762260,0,3226203,2,2762224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3227381,2763282,2,3227383,0,2763270,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3228573,2764308,0,3228575,0,2764248,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3229761,2765332,0,3229755,14,2765322,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3230929,2766354,2,3230931,0,2766330,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3232113,2767380,0,3232115,0,2767336,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3233299,2768402,2,3233301,0,2768388,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3234487,2769428,0,3234483,6,2769420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3235673,2770452,0,3235675,0,2770428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3236875,2771472,6,3236877,0,2771382,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3238063,2772498,2,3238065,0,2772480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3239253,2773524,0,3239255,0,2773510,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3240429,2774546,2,3240433,0,2774544,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3241595,2775570,2,3241597,0,2775564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1388297,2776596,0,3242769,0,2776596,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3243933,2777620,0,3243939,20,2777592,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3245125,2778644,0,3245127,0,2778640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1389833,2779668,0,3246309,0,2779668,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3247497,2780690,2,3247499,0,2780682,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3248675,2781716,0,3248673,2,2781696,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3249851,2782738,2,3249843,16,2782724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3251035,2783760,6,3251033,2,2783718,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3252205,2784786,2,3252207,4,2784754,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5440 (h : Reached ⟨3253389,2785812,0,3253393,0,2785800,false,true⟩) : Reached ⟨3291223,2818580,0,3291219,4,2818528,false,true⟩ :=
  let h := advance_block h 9 ⟨3254567,2786836,0,3254565,2,2786832,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3255737,2787860,0,3255735,2,2787856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1394441,2788884,0,3256923,0,2788884,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3258115,2789904,6,3258117,0,2789884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3259285,2790930,2,3259287,0,2790924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3260485,2791954,2,3260487,2,2791884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3261681,2792980,0,3261685,0,2792972,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3262847,2794004,0,3262845,2,2793994,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3264029,2795026,4,3264031,0,2795016,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3265213,2796052,0,3265215,0,2796030,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3266411,2797068,54,3266413,0,2797038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3267579,2798100,0,3267587,0,2798080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3268769,2799120,10,3268767,2,2799108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3269941,2800146,2,3269943,0,2800104,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1400587,2801170,4,3271133,0,2801170,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3272293,2802196,0,3272295,0,2802168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3273481,2803220,0,3273477,4,2803212,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3274653,2804244,0,3274655,0,2804172,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3275841,2805264,6,3275845,0,2805208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3277057,2806292,0,3277041,258,2806272,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1403657,2807316,0,3278251,0,2807316,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3279425,2808340,0,3279423,2,2808324,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3280587,2809362,2,3280585,2,2809344,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3281769,2810388,0,3281763,10,2810358,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3282933,2811412,0,3282935,0,2811396,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3284131,2812434,4,3284133,0,2812428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3285303,2813460,0,3285305,0,2813412,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3286473,2814480,6,3286475,0,2814450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3287665,2815506,2,3287667,0,2815504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3288857,2816532,0,3288855,2,2816484,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3290035,2817556,0,3290037,16,2817540,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5504 (h : Reached ⟨3291223,2818580,0,3291219,4,2818528,false,true⟩) : Reached ⟨3328999,2851348,0,3329001,0,2851336,false,true⟩ :=
  let h := advance_block h 9 ⟨3292419,2819604,0,3292423,0,2819586,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3293577,2820628,0,3293581,0,2820612,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3294745,2821650,2,3294747,0,2821644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3295931,2822676,0,3295929,2,2822660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3297111,2823700,0,3297117,2,2823690,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3298309,2824724,0,3298305,4,2824716,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3299473,2825746,2,3299469,6,2825728,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3300625,2826772,0,3300627,0,2826738,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3301795,2827794,2,3301797,0,2827770,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3302967,2828820,0,3302971,0,2828814,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1414921,2829844,0,3304145,2,2829844,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3305345,2830866,2,3305347,0,2830830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3306535,2831890,4,3306531,4,2831864,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3307713,2832914,2,3307715,0,2832894,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3308897,2833940,0,3308889,20,2833908,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3310091,2834964,0,3310093,0,2834940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1417993,2835988,0,3311273,0,2835988,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3312461,2837010,2,3312463,0,2836980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3313635,2838036,0,3313641,0,2838004,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3314817,2839060,0,3314823,0,2839056,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3316003,2840084,0,3316005,0,2840080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3317195,2841108,0,3317193,2,2841036,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3318365,2842132,0,3318363,2,2842084,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3319525,2843154,2,3319527,2,2843136,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1422089,2844180,0,3320705,0,2844180,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1422601,2845204,0,3321883,0,2845204,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3323091,2846226,2,3323089,2,2846214,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3324253,2847250,2,3324249,6,2847210,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3325461,2848276,0,3325455,28,2848248,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3326643,2849298,2,3326645,0,2849208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3327815,2850324,0,3327813,2,2850280,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5568 (h : Reached ⟨3328999,2851348,0,3329001,0,2851336,false,true⟩) : Reached ⟨3366719,2884116,0,3366717,2,2884110,false,true⟩ :=
  let h := advance_block h 9 ⟨3330187,2852372,0,3330183,4,2852340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1426699,2853390,22,3331363,0,2853390,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3332531,2854416,6,3332525,14,2854380,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3333699,2855444,0,3333705,2,2855416,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1428233,2856468,0,3334869,0,2856468,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3336047,2857488,6,3336049,0,2857420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3337221,2858514,2,3337223,0,2858500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3338403,2859540,0,3338401,2,2859528,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1430281,2860564,0,3339597,0,2860564,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3340777,2861588,0,3340779,0,2861580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3341975,2862612,0,3341983,0,2862556,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3343173,2863636,0,3343175,0,2863620,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3344337,2864658,2,3344341,0,2864628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1432841,2865684,0,3345525,0,2865684,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1433353,2866708,0,3346693,0,2866708,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3347865,2867730,2,3347863,2,2867700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3349067,2868756,0,3349059,20,2868738,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3350235,2869780,0,3350237,0,2869776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3351433,2870790,254,3351435,0,2870748,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3352581,2871828,0,3352585,0,2871820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3353763,2872852,0,3353765,0,2872836,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3354937,2873876,0,3354939,0,2873862,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3356113,2874894,14,3356115,0,2874850,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3357279,2875924,0,3357283,0,2875914,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3358437,2876948,0,3358443,4,2876916,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3359605,2877972,0,3359603,2,2877960,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3360783,2878994,2,3360789,2,2878890,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3361975,2880020,0,3361971,4,2879976,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3363111,2881042,2,3363117,4,2881020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3364293,2882068,0,3364295,0,2882058,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3365503,2883090,2,3365505,0,2883084,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5632 (h : Reached ⟨3366719,2884116,0,3366717,2,2884110,false,true⟩) : Reached ⟨3404599,2916884,0,3404595,6,2916858,false,true⟩ :=
  let h := advance_block h 9 ⟨3367899,2885140,0,3367903,0,2885100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3369091,2886162,2,3369087,4,2886148,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3370281,2887188,0,3370285,0,2887170,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3371473,2888212,0,3371475,0,2888208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3372637,2889234,2,3372635,2,2889222,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3373805,2890260,0,3373807,0,2890236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3374993,2891284,0,3374991,2,2891200,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3376165,2892308,0,3376161,6,2892264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3377369,2893330,2,3377367,2,2893320,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3378569,2894356,0,3378567,2,2894340,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3379739,2895378,2,3379743,0,2895318,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3380907,2896404,0,3380909,0,2896384,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3382075,2897428,0,3382071,6,2897376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3383261,2898450,2,3383263,0,2898424,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3384433,2899476,0,3384435,0,2899468,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1450249,2900500,0,3385635,0,2900500,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3386815,2901522,2,3386817,0,2901520,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3388025,2902548,0,3388027,0,2902536,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3389195,2903572,0,3389193,2,2903526,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3390379,2904594,2,3390381,0,2904564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3391561,2905620,0,3391557,4,2905614,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3392713,2906644,0,3392715,0,2906640,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3393905,2907668,0,3393903,2,2907660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3395089,2908692,0,3395085,6,2908680,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3396277,2909716,0,3396279,0,2909700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3397463,2910738,2,3397465,0,2910736,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3398653,2911764,0,3398655,0,2911740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1456393,2912788,0,3399807,0,2912788,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3400987,2913810,2,3400989,0,2913780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3402185,2914836,0,3402187,0,2914824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3403377,2915860,0,3403379,0,2915844,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5696 (h : Reached ⟨3404599,2916884,0,3404595,6,2916858,false,true⟩) : Reached ⟨3442429,2949652,0,3442425,4,2949588,false,true⟩ :=
  let h := advance_block h 9 ⟨3405741,2917908,0,3405745,0,2917824,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3406915,2918928,6,3406919,0,2918916,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3408095,2919956,0,3408093,2,2919924,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3409299,2920980,0,3409301,2,2920962,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3410473,2922004,0,3410475,0,2922000,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3411677,2923028,0,3411669,16,2923024,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3412869,2924052,0,3412871,2,2924020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3414051,2925072,6,3414053,0,2925048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3415225,2926100,0,3415221,4,2926096,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1463563,2927122,4,3416393,0,2927122,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3417579,2928148,0,3417581,0,2928100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3418751,2929170,2,3418755,0,2929164,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1465097,2930196,0,3419925,2,2930196,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3421119,2931220,0,3421127,0,2931180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3422305,2932244,0,3422295,36,2932236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3423469,2933266,2,3423453,258,2933208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3424647,2934292,0,3424653,0,2934288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3425839,2935314,2,3425841,0,2935260,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3427025,2936340,0,3427029,0,2936328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3428213,2937360,6,3428215,0,2937348,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3429385,2938386,2,3429391,0,2938376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3430557,2939412,0,3430561,0,2939382,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3431741,2940436,0,3431743,0,2940400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3432927,2941458,2,3432925,2,2941450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3434115,2942484,0,3434117,0,2942436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3435285,2943508,0,3435289,0,2943504,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3436491,2944530,2,3436493,0,2944516,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1472777,2945556,0,3437693,0,2945556,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3438881,2946580,0,3438879,2,2946510,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3440061,2947602,2,3440065,0,2947588,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1474313,2948628,0,3441247,0,2948628,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5760 (h : Reached ⟨3442429,2949652,0,3442425,4,2949588,false,true⟩) : Reached ⟨3480103,2982420,0,3480105,0,2982400,false,true⟩ :=
  let h := advance_block h 9 ⟨3443601,2950676,0,3443607,2,2950644,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3444811,2951700,0,3444807,4,2951688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3446001,2952724,0,3446005,0,2952720,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3447151,2953746,2,3447153,0,2953740,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3448331,2954770,2,3448323,18,2954760,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3449515,2955792,6,3449517,0,2955790,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3450717,2956818,2,3450715,2,2956776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3451887,2957844,0,3451891,0,2957836,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3453047,2958868,0,3453045,2,2958820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3454229,2959892,0,3454221,16,2959884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3455415,2960916,0,3455419,0,2960868,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3456591,2961938,2,3456595,0,2961876,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3457765,2962962,2,3457769,0,2962956,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3458953,2963988,0,3458955,0,2963982,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3460107,2965008,6,3460105,2,2964996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3461287,2966036,0,3461283,6,2966008,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1483529,2967060,0,3462471,0,2967060,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3463635,2968084,0,3463639,0,2968074,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3464795,2969106,2,3464797,0,2969070,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3465985,2970132,0,3465987,0,2970100,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3467155,2971152,6,3467159,0,2971140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1486091,2972178,4,3468351,0,2972178,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3469531,2973204,0,3469533,0,2973180,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3470711,2974228,0,3470709,2,2974218,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3471875,2975250,2,3471877,0,2975244,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3473069,2976270,14,3473067,2,2976268,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3474249,2977296,6,3474245,6,2977242,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3475415,2978324,0,3475419,0,2978310,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1489673,2979348,0,3476585,0,2979348,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3477747,2980370,2,3477749,0,2980368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3478931,2981396,0,3478929,2,2981356,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5824 (h : Reached ⟨3480103,2982420,0,3480105,0,2982400,false,true⟩) : Reached ⟨3517785,3015186,2,3517787,0,3015180,false,true⟩ :=
  let h := advance_block h 9 ⟨3481285,2983442,2,3481287,2,2983440,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3482455,2984468,0,3482451,6,2984448,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3483609,2985492,0,3483613,32,2985474,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1493257,2986516,0,3484799,0,2986516,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1493771,2987538,4,3485961,0,2987538,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3487137,2988564,0,3487141,0,2988528,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3488309,2989584,6,3488315,0,2989564,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3489477,2990610,2,3489479,0,2990604,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1495817,2991636,0,3490645,64,2991636,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3491851,2992660,0,3491853,0,2992638,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3493043,2993682,2,3493045,0,2993670,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3494229,2994708,0,3494227,2,2994696,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3495399,2995732,0,3495403,0,2995728,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3496581,2996754,2,3496577,4,2996724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3497741,2997778,4,3497745,0,2997688,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3498923,2998800,6,3498925,0,2998776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3500113,2999828,0,3500109,20,2999776,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3501263,3000852,0,3501265,0,3000840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1500937,3001876,0,3502443,0,3001876,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3503637,3002898,2,3503635,10,3002892,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1501961,3003924,0,3504837,0,3003924,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3506019,3004948,0,3506025,0,3004940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3507169,3005972,0,3507171,0,3005940,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3508349,3006994,4,3508347,2,3006990,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3509527,3008016,6,3509525,2,3007980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3510705,3009042,2,3510711,8,3009040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3511897,3010068,0,3511899,0,3010062,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3513099,3011092,0,3513103,0,3011044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3514277,3012116,0,3514273,4,3012058,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3515463,3013140,0,3515465,0,3013122,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3516623,3014160,6,3516627,0,3014148,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5888 (h : Reached ⟨3517785,3015186,2,3517787,0,3015180,false,true⟩) : Reached ⟨3555475,3047956,0,3555477,0,3047940,false,true⟩ :=
  let h := advance_block h 9 ⟨3518961,3016212,0,3518965,0,3016182,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3520155,3017234,2,3520161,4,3017172,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3521345,3018258,4,3521347,0,3018256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3522507,3019284,0,3522505,2,3019258,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3523675,3020308,0,3523677,0,3020286,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3524849,3021330,2,3524851,0,3021300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3526011,3022356,0,3526015,0,3022288,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1511689,3023380,0,3527173,0,3023380,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3528369,3024402,2,3528371,0,3024390,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1512713,3025428,0,3529533,0,3025428,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3530705,3026452,0,3530709,0,3026436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3531905,3027476,0,3531903,2,3027450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3533085,3028500,0,3533089,0,3028464,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3534277,3029524,0,3534261,256,3029496,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3535469,3030548,0,3535467,2,3030540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3536635,3031566,38,3536639,0,3031512,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3537809,3032596,0,3537813,0,3032574,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3538969,3033618,4,3538971,0,3033540,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3540153,3034644,0,3540147,12,3034632,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3541315,3035668,0,3541317,0,3035634,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3542491,3036690,2,3542493,0,3036684,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3543673,3037716,0,3543675,0,3037656,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3544833,3038740,0,3544839,0,3038724,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3546035,3039762,2,3546039,0,3039744,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3547215,3040788,0,3547227,2,3040764,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3548419,3041812,0,3548421,0,3041808,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3549581,3042834,2,3549583,0,3042792,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3550755,3043860,0,3550761,0,3043828,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3551929,3044880,6,3551931,0,3044856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3553111,3045906,2,3553113,0,3045900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3554277,3046932,0,3554281,0,3046908,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q5952 (h : Reached ⟨3555475,3047956,0,3555477,0,3047940,false,true⟩) : Reached ⟨3593223,3080724,0,3593225,0,3080676,false,true⟩ :=
  let h := advance_block h 9 ⟨3556653,3048980,0,3556659,0,3048948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3557841,3050000,10,3557847,0,3049980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3559023,3051028,0,3559017,28,3051012,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3560217,3052050,2,3560219,0,3051996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3561383,3053076,0,3561385,0,3053070,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3562551,3054100,0,3562553,0,3054096,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3563737,3055122,2,3563739,0,3055108,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3564921,3056148,0,3564927,0,3056144,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3566113,3057172,0,3566115,0,3057156,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3567287,3058194,2,3567291,0,3058188,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3568495,3059220,0,3568497,0,3059208,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3569669,3060244,0,3569667,6,3060216,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3570859,3061266,2,3570861,0,3061254,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3572041,3062290,2,3572037,6,3062256,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3573191,3063316,0,3573189,2,3063312,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3574369,3064340,0,3574371,0,3064324,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1532681,3065364,0,3575541,0,3065364,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3576735,3066388,0,3576737,0,3066328,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3577899,3067410,2,3577901,0,3067384,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1534217,3068436,0,3579081,0,3068436,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3580239,3069460,0,3580245,0,3069450,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3581425,3070484,0,3581427,0,3070356,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3582601,3071508,0,3582603,0,3071490,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3583791,3072532,0,3583785,14,3072522,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3584977,3073554,2,3584979,0,3073476,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3586149,3074580,0,3586151,0,3074550,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1537801,3075604,0,3587355,2,3075604,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3588551,3076628,0,3588547,4,3076624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3589701,3077652,0,3589695,10,3077616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3590889,3078676,0,3590895,4,3078660,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3592057,3079698,2,3592059,0,3079692,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q6016 (h : Reached ⟨3593223,3080724,0,3593225,0,3080676,false,true⟩) : Reached ⟨3631173,3113490,2,3631175,0,3113440,false,true⟩ :=
  let h := advance_block h 9 ⟨1540873,3081748,0,3594405,0,3081748,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3595593,3082770,2,3595595,0,3082758,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3596789,3083796,0,3596785,4,3083742,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3597975,3084820,0,3597979,8,3084768,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3599165,3085842,2,3599167,0,3085830,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3600333,3086868,0,3600335,0,3086856,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3601537,3087890,2,3601539,0,3087820,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3602709,3088914,2,3602711,0,3088900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3603881,3089940,0,3603879,2,3089910,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3605073,3090964,0,3605075,0,3090948,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3606253,3091986,2,3606257,0,3091980,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3607457,3093012,0,3607455,18,3092994,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3608637,3094036,0,3608641,0,3094020,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3609843,3095058,2,3609845,0,3095044,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3611027,3096084,0,3611025,2,3096054,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3612203,3097108,0,3612201,2,3097104,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3613407,3098130,2,3613409,0,3098124,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1549577,3099156,0,3614597,0,3099156,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3615765,3100180,0,3615771,2,3100168,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3616949,3101202,2,3616953,0,3101190,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3618149,3102228,0,3618147,2,3102222,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3619317,3103252,0,3619315,2,3103248,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3620481,3104274,2,3620483,0,3104248,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3621679,3105300,0,3621681,0,3105270,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3622891,3106320,6,3622893,0,3106314,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3624065,3107348,0,3624069,0,3107298,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3625261,3108372,0,3625263,0,3108348,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3626433,3109396,0,3626439,256,3109390,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3627611,3110420,0,3627609,2,3110400,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3628795,3111440,10,3628797,0,3111436,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3629985,3112466,2,3629989,0,3112404,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q6080 (h : Reached ⟨3631173,3113490,2,3631175,0,3113440,false,true⟩) : Reached ⟨3668803,3146256,18,3668809,0,3146224,false,true⟩ :=
  let h := advance_block h 9 ⟨3632335,3114516,0,3632337,2,3114492,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3633535,3115540,0,3633537,0,3115536,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3634711,3116562,2,3634713,0,3116560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3635879,3117588,0,3635883,0,3117580,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3637039,3118612,0,3637041,0,3118608,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3638221,3119636,0,3638223,0,3119616,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3639391,3120660,0,3639393,0,3120624,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3640575,3121684,0,3640581,0,3121630,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3641771,3122708,0,3641769,34,3122700,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3642939,3123732,0,3642945,2,3123654,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1562377,3124756,0,3644121,0,3124756,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3645283,3125778,2,3645285,0,3125766,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3646475,3126802,4,3646473,2,3126780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3647639,3127828,0,3647643,0,3127818,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3648809,3128850,2,3648811,0,3128840,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3649971,3129874,4,3649973,0,3129868,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3651149,3130896,6,3651151,0,3130884,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3652291,3131924,0,3652293,0,3131896,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3653475,3132948,0,3653479,0,3132904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3654635,3133968,6,3654637,2,3133908,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3655841,3134996,0,3655839,2,3134988,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3657027,3136020,0,3657031,0,3135996,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1568521,3137044,0,3658227,2,3137044,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3659405,3138068,0,3659397,16,3138048,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3660561,3139092,0,3660565,4,3139080,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3661725,3140116,0,3661731,0,3140088,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3662913,3141138,2,3662915,0,3141064,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3664109,3142160,6,3664101,20,3142060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3665291,3143188,0,3665289,2,3143170,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3666477,3144210,2,3666479,0,3144204,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1572617,3145236,0,3667645,0,3145236,true,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q6144 (h : Reached ⟨3668803,3146256,18,3668809,0,3146224,false,true⟩) : Reached ⟨1589513,3179028,0,3706671,0,3179028,true,true⟩ :=
  let h := advance_block h 9 ⟨3670015,3147282,2,3670011,4,3147228,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3671195,3148308,0,3671193,2,3148272,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3672391,3149330,2,3672381,36,3149300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3673573,3150354,2,3673571,2,3150300,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3674741,3151380,0,3674743,0,3151368,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3675927,3152404,0,3675933,0,3152352,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3677133,3153426,2,3677135,8,3153402,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3678343,3154450,2,3678339,4,3154438,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3679537,3155476,0,3679539,0,3155460,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3680713,3156500,0,3680715,0,3156438,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3681875,3157524,0,3681877,0,3157500,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3683045,3158548,0,3683043,2,3158460,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3684223,3159570,4,3684219,4,3159558,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3685393,3160596,0,3685395,0,3160560,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3686571,3161620,0,3686575,0,3161598,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3687751,3162642,2,3687753,0,3162630,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3688947,3163668,0,3688949,0,3163656,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3690115,3164692,0,3690105,60,3164670,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3691303,3165714,2,3691311,0,3165628,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1583369,3166740,0,3692497,0,3166740,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3693645,3167760,6,3693647,0,3167730,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3694853,3168786,2,3694855,0,3168780,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3696039,3169812,0,3696041,0,3169800,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3697239,3170836,0,3697245,0,3170818,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3698407,3171860,0,3698409,0,3171804,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3699597,3172880,10,3699603,2,3172870,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3700769,3173908,0,3700767,2,3173904,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3701957,3174930,2,3701961,0,3174900,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1587977,3175956,0,3703145,0,3175956,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3704333,3176980,0,3704331,2,3176898,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3705507,3178004,0,3705513,6,3177966,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem q6208 (h : Reached ⟨1589513,3179028,0,3706671,0,3179028,true,true⟩) : Reached ⟨3735045,3203604,0,3735053,0,3203596,false,true⟩ :=
  let h := advance_block h 9 ⟨3707845,3180048,6,3707851,0,3180040,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3709045,3181074,2,3709047,0,3181038,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3710187,3182100,0,3710191,0,3182060,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3711363,3183124,0,3711365,2,3183102,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3712563,3184146,2,3712565,0,3184140,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3713749,3185172,0,3713745,4,3185164,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3714927,3186196,0,3714931,0,3186138,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3716099,3187220,0,3716097,2,3187210,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3717279,3188244,0,3717285,0,3188224,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3718475,3189268,0,3718471,4,3189264,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3719647,3190290,2,3719649,0,3190236,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3720835,3191316,0,3720837,0,3191308,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨1596169,3192340,0,3722031,0,3192340,true,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3723197,3193364,0,3723195,2,3193336,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3724387,3194386,4,3724385,2,3194376,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3725571,3195412,0,3725575,0,3195408,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3726775,3196434,2,3726777,0,3196428,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3727963,3197460,0,3727959,4,3197418,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3729141,3198484,0,3729145,0,3198460,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3730345,3199508,0,3730347,2,3199420,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3731543,3200530,2,3731529,148,3200516,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3732715,3201552,6,3732721,0,3201480,false,true⟩ (by decide +kernel)
  let h := advance_block h 9 ⟨3733891,3202580,0,3733893,0,3202570,false,true⟩ (by decide +kernel)
  advance_block h 9 _ (by decide +kernel)
theorem link1 (h : Reached start) : Reached ⟨196873,393748,0,472587,0,393748,true,true⟩ := (q704 (q640 (q576 (q512 (q448 (q384 (q320 (q256 (q192 (q128 (q64 (q0 h))))))))))))
theorem link2 (h : Reached ⟨196873,393748,0,472587,0,393748,true,true⟩) : Reached ⟨934533,786964,0,934527,14,786954,false,true⟩ := (q1472 (q1408 (q1344 (q1280 (q1216 (q1152 (q1088 (q1024 (q960 (q896 (q832 (q768 h))))))))))))
theorem link3 (h : Reached ⟨934533,786964,0,934527,14,786954,false,true⟩) : Reached ⟨1393389,1180180,0,1393393,0,1180156,false,true⟩ := (q2240 (q2176 (q2112 (q2048 (q1984 (q1920 (q1856 (q1792 (q1728 (q1664 (q1600 (q1536 h))))))))))))
theorem link4 (h : Reached ⟨1393389,1180180,0,1393393,0,1180156,false,true⟩) : Reached ⟨1850517,1573396,0,1850519,0,1573390,false,true⟩ := (q3008 (q2944 (q2880 (q2816 (q2752 (q2688 (q2624 (q2560 (q2496 (q2432 (q2368 (q2304 h))))))))))))
theorem link5 (h : Reached ⟨1850517,1573396,0,1850519,0,1573390,false,true⟩) : Reached ⟨2306485,1966612,0,2306487,0,1966596,false,true⟩ := (q3776 (q3712 (q3648 (q3584 (q3520 (q3456 (q3392 (q3328 (q3264 (q3200 (q3136 (q3072 h))))))))))))
theorem link6 (h : Reached ⟨2306485,1966612,0,2306487,0,1966596,false,true⟩) : Reached ⟨2761321,2359828,0,2761323,0,2359812,false,true⟩ := (q4544 (q4480 (q4416 (q4352 (q4288 (q4224 (q4160 (q4096 (q4032 (q3968 (q3904 (q3840 h))))))))))))
theorem link7 (h : Reached ⟨2761321,2359828,0,2761323,0,2359812,false,true⟩) : Reached ⟨3215553,2753044,0,3215555,2,2753028,false,true⟩ := (q5312 (q5248 (q5184 (q5120 (q5056 (q4992 (q4928 (q4864 (q4800 (q4736 (q4672 (q4608 h))))))))))))
theorem link8 (h : Reached ⟨3215553,2753044,0,3215555,2,2753028,false,true⟩) : Reached ⟨3668803,3146256,18,3668809,0,3146224,false,true⟩ := (q6080 (q6016 (q5952 (q5888 (q5824 (q5760 (q5696 (q5632 (q5568 (q5504 (q5440 (q5376 h))))))))))))
theorem link9 (h : Reached ⟨3668803,3146256,18,3668809,0,3146224,false,true⟩) : Reached ⟨3735045,3203604,0,3735053,0,3203596,false,true⟩ := (q6208 (q6144 h))
theorem link10 (h : Reached start) : Reached ⟨3735045,3203604,0,3735053,0,3203596,false,true⟩ := (link9 (link8 (link7 (link6 (link5 (link4 (link3 (link2 (link1 h)))))))))
theorem r6256 : Reached ⟨3735045,3203604,0,3735053,0,3203596,false,true⟩ := link10 r0

theorem finite_check : FiniteClaim := finite_of_end r6256 (by decide) (by decide) (by decide) (by decide)

end Greedy373

theorem OMA.solution : type_of% @OMA.S_oeis_a372078.main :=
  Greedy373.solved Greedy373.finite_check
