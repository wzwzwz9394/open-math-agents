import OMAStatements.S_oeis_a373789
import Mathlib

/-!
# Records of the inverse of A373390

We prove successor bounds for composite terms by strong induction on the
value of the term. Beyond a finite initial segment the bounds follow from
counting earlier choices in three arithmetic progressions. The weight used
in counting is an inverse density, and the exceptional runs are controlled
by disjoint events in a finite space of two-colorings of primes.

For a missing composite value x each prime in (0.82x,x] first appears as a
factor of a term larger than x. The successor bounds imply that each such
term lies in an exceptional run, and any one run can contain at most two
such first occurrences. Explicit prime counts give the contradiction.

The verification of the finite initial segment is included. All numerical
certificates are checked by the Lean kernel.
-/

/- Below we reuse the basic greedy-sequence lemmas of Takagi-Keen, R1 for A373789.
https://github.com/lefttosolve2/open-math-agents/pull/278849 -/

/-!
The prime-order argument, from selected through prime_order, is adapted
from Air-crypto's proof for A373390. The list recurrence is handled here.
Source: https://github.com/lefttosolve2/open-math-agents/pull/175401
-/
namespace Greedy373
open OMA.S_oeis_a373789

theorem len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem at_succ (n : ℕ) : a (n+1) = OMA.S_oeis_a373789.next (terms n) := by
  simp [a, terms]

theorem entry {n j : ℕ} (hj : j < n) : (terms n).getD j 0 = a (j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [terms, List.getD]
    by_cases h : j < n
    · rw [List.getElem?_append_left (by rw [len]; exact h)]
      exact ih h
    · have e : j = n := by omega
      subst j
      rw [List.getElem?_append_right (by rw [len]), len, Nat.sub_self, at_succ]
      rfl

theorem mem_iff {n x : ℕ} :
    x ∈ terms n ↔ ∃ j, 0 < j ∧ j ≤ n ∧ a j = x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, List.mem_append, ih, List.mem_singleton, ← at_succ]
    constructor
    · rintro (⟨i, hi, hi', e⟩ | e)
      · exact ⟨i, hi, by omega, e⟩
      · exact ⟨n+1, by omega, le_rfl, e.symm⟩
    · rintro ⟨i, hi, hi', e⟩
      by_cases h : i ≤ n
      · exact Or.inl ⟨i, hi, h, e⟩
      · have : i = n+1 := by omega
        exact Or.inr (by rw [← this, e])

theorem seed {n : ℕ} (hn : n ≤ 3) : a n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [at_succ, OMA.S_oeis_a373789.next, len, if_pos (by omega)]

theorem rule {n : ℕ} (hn : 3 < n) : a n = sInf {x | (0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
      Nat.Coprime x (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd x (a i))} := by
  obtain _ | n := n
  · omega
  rw [at_succ, OMA.S_oeis_a373789.next, len, if_neg (by omega)]
  congr 1
  ext x
  change (0 < x ∧ x ∉ terms n ∧ x.Coprime (a n) ∧
    ∃ j, j + 1 < n ∧ 1 < Nat.gcd x ((terms n).getD j 0)) ↔ (0 < x ∧ (∀ i, 0 < i → i < (n+1) → a i ≠ x) ∧
      Nat.Coprime x (a ((n+1)-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ (n+1) ∧ 1 < Nat.gcd x (a i))
  constructor
  · rintro ⟨hx, hf, hc, i, hi, hg⟩
    rw [entry (show i < n by omega)] at hg
    exact ⟨hx, fun j hj hjn e => hf (mem_iff.mpr ⟨j, hj, by omega, e⟩),
      hc, i+1, by omega, by omega, hg⟩
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    refine ⟨hx, ?_, hc, i-1, by omega, ?_⟩
    · intro h
      obtain ⟨j,hj,hjn,e⟩ := mem_iff.mp h
      exact hf j hj (by omega) e
    · rw [entry (show i-1 < n by omega), Nat.sub_add_cancel hi]
      exact hg

theorem selected {n : ℕ} (hn : 3 < n) : (0 < (a n) ∧ (∀ i, 0 < i → i < n → a i ≠ (a n)) ∧
      Nat.Coprime (a n) (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd (a n) (a i)) := by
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
    have hy : (0 < y ∧ (∀ i, 0 < i → i < n → a i ≠ y) ∧
      Nat.Coprime y (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd y (a i)) := by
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
    exact Nat.sInf_mem (s := {x | (0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
      Nat.Coprime x (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd x (a i))}) ⟨y,hy⟩

theorem minimal {n x : ℕ} (hn : 3 < n) (hx : (0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
      Nat.Coprime x (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < Nat.gcd x (a i))) : a n ≤ x := by
  rw [rule hn]
  exact Nat.sInf_le hx

theorem pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases h : n ≤ 3
  · simpa [seed h] using hn
  · exact (selected (by omega)).1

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

theorem gcd_gt {p x y : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hpx : p ∣ x) (hpy : p ∣ y) : 1 < x.gcd y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hpx hpy))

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

theorem arbitrarily_large_values (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  simpa [Filter.eventually_atTop] using
    injective.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop B)

theorem fresh_predecessor {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ m, N ≤ m ∧ 0 < m ∧ ¬p ∣ a m := by
  by_cases h : p ∣ a (N+1)
  · refine ⟨N+2, by omega, by omega, ?_⟩
    intro h'
    exact not_prev_dvd hp (show 0 < N+1 by omega) h' h
  · exact ⟨N+1,by omega,by omega,h⟩

theorem prime_factor_appears {p : ℕ} (hp : p.Prime) :
    ∃ i, 0 < i ∧ p ∣ a i := by
  by_contra! h
  obtain ⟨N,hN⟩ := arbitrarily_large_values (2*p)
  obtain ⟨m,hm,hm0,hm2⟩ := fresh_predecessor Nat.prime_two (max N 4)
  have H : (0 < (2*p) ∧ (∀ i, 0 < i → i < (m+1) → a i ≠ (2*p)) ∧
      Nat.Coprime (2*p) (a ((m+1)-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ (m+1) ∧ 1 < Nat.gcd (2*p) (a i)) := by
    refine ⟨Nat.mul_pos (by decide) hp.pos, ?_, ?_, 2, by decide, by omega, ?_⟩
    · intro i hi hin he
      have hd : p ∣ a i := he ▸ dvd_mul_left p 2
      exact h i hi hd
    · rw [Nat.add_sub_cancel]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hm2).mul_left
        (hp.coprime_iff_not_dvd.mpr (h m hm0))
    · rw [seed (by decide : 2 ≤ 3)]
      exact gcd_gt Nat.prime_two (Nat.mul_pos (by decide) hp.pos) (dvd_mul_right 2 p) dvd_rfl
  exact (not_lt_of_ge (minimal (by omega) H)) (hN (m+1) (by omega))

theorem prime_appears {p : ℕ} (hp : p.Prime) : ∃ i, 0 < i ∧ a i = p := by
  obtain ⟨i,hi,hd⟩ := prime_factor_appears hp
  by_contra! h
  obtain ⟨N,hN⟩ := arbitrarily_large_values p
  obtain ⟨m,hm,hm0,hmP⟩ := fresh_predecessor hp (max (max N 4) (i+1))
  have H : (0 < p ∧ (∀ i, 0 < i → i < (m+1) → a i ≠ p) ∧
      Nat.Coprime p (a ((m+1)-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ (m+1) ∧ 1 < Nat.gcd p (a i)) := prime_eligible hp hi (by omega) hd (by simpa using hmP)
    (fun j hj _ => h j hj)
  exact (not_lt_of_ge (minimal (by omega) H)) (hN (m+1) (by omega))

theorem index_gt_three {p n : ℕ} (hp : 3 < p) (hn : 0 < n)
    (h : p ∣ a n) : 3 < n := by
  by_contra! H
  rw [seed H] at h
  have := Nat.le_of_dvd hn h
  omega

theorem factor_before_prime {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hj : 0 < j) (h : a j = p) : ∃ i, 0 < i ∧ i+2 ≤ j ∧ p ∣ a i := by
  have hj3 := index_gt_three hp3 hj (h ▸ dvd_rfl)
  obtain ⟨i,hi,hij,hg⟩ := (selected hj3).2.2.2
  rw [h] at hg
  refine ⟨i,hi,hij,?_⟩
  by_contra hn
  have he : p.Coprime (a i) := hp.coprime_iff_not_dvd.mpr hn
  exact (ne_of_gt hg) he

theorem at_most_one {p i j t : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ht : a t = p) (hi : 0 < i) (hj : 0 < j) (hit : i < t) (hjt : j < t)
    (hpi : p ∣ a i) (hpj : p ∣ a j) : i = j := by
  have aux (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u < v) (hvt : v < t)
      (hpu : p ∣ a u) (hpv : p ∣ a v) : False := by
    have hv3 := index_gt_three hp3 hv hpv
    have hn : ¬p ∣ a (v-1) := by
      have he : v-1+1=v := by omega
      exact not_prev_dvd hp (by omega) (he ▸ hpv)
    have huv2 : u+2 ≤ v := by
      by_contra! hh
      have he : v-1=u := by omega
      exact hn (he ▸ hpu)
    have hf : ∀ w, 0 < w → w < v → a w ≠ p := by
      intro w hw hwv he
      have eq := injective (he.trans ht.symm)
      omega
    have hm := minimal hv3 (prime_eligible hp hu huv2 hpu hn hf)
    have hle := Nat.le_of_dvd (pos hv) hpv
    have eq := injective ((Nat.le_antisymm hm hle).trans ht.symm)
    omega
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (aux i j hi hj hh hjt hpi hpj).elim
  · exact hh
  · exact (aux j i hj hi hh hit hpj hpi).elim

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
  have Hx : (0 < (p*m) ∧ (∀ i, 0 < i → i < j → a i ≠ (p*m)) ∧
      Nat.Coprime (p*m) (a (j-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ j ∧ 1 < Nat.gcd (p*m) (a i)) := by
    refine ⟨hpm, ?_, ?_, i, hi,hij,gcd_gt hr hpm (hrm.trans (dvd_mul_left m p)) hri⟩
    · intro u hu huj he
      have h : p ∣ a u := he ▸ dvd_mul_right p m
      exact hp_before u hu huj h
    · have hm' : m.Coprime (a (j-1)) := hc.of_dvd_left (by rw [hm]; exact dvd_mul_left m q)
      exact (hp.coprime_iff_not_dvd.mpr (hp_before (j-1) (by omega) (by omega))).mul_left hm'
  have hless := Nat.mul_lt_mul_of_pos_right hpq hm0
  rw [← hm] at hless
  exact (not_lt_of_ge (minimal hj3 Hx)) hless

theorem prime_order {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hi : 0 < i) (hj : 0 < j) (hip : a i = p) (hjq : a j = q) : i < j := by
  by_cases hp3 : p ≤ 3
  · have he : i = p := injective (hip.trans (seed hp3).symm)
    by_contra! h
    have hseed := seed (show j ≤ 3 by omega)
    omega
  have hq3 : 3 < q := by omega
  by_contra! h
  have hji : j < i := by
    by_contra! h'
    have he : i = j := by omega
    rw [he, hjq] at hip
    omega
  obtain ⟨u,hu,huj,hqu⟩ := factor_before_prime hq hq3 hj hjq
  obtain ⟨v,hv,hvu,hpv⟩ := factor_order hp hq hpq hu hqu
  have hpnot : ¬p ∣ a (j-1) := by
    intro H
    have he := at_most_one hp (by omega) hip hv (by omega : 0 < j-1) (by omega)
      (by omega) hpv H
    omega
  have hf : ∀ w, 0 < w → w < j → a w ≠ p := by
    intro w _ hw he
    have heq := injective (he.trans hip.symm)
    omega
  have hj3 : 3 < j := by omega
  have hpelig := prime_eligible hp hv (show v+2 ≤ j by omega) hpv hpnot hf
  have hle := minimal hj3 hpelig
  omega

theorem choice_eq {L : List ℕ} {x : ℕ} (hlen : 3 ≤ L.length)
    (hx : 0 < x ∧ x ∉ L ∧ x.Coprime (L.getLastD 0) ∧
      ∃ j : Fin L.length, j.val + 1 < L.length ∧ 1 < x.gcd (L.getD j.val 0))
    (hmin : ∀ y : Fin x, ¬ (0 < y.val ∧ y.val ∉ L ∧ y.val.Coprime (L.getLastD 0) ∧
      ∃ j : Fin L.length, j.val + 1 < L.length ∧ 1 < y.val.gcd (L.getD j.val 0))) :
    OMA.S_oeis_a373789.next L = x := by
  rw [OMA.S_oeis_a373789.next, if_neg (by omega)]
  let S := {m : ℕ | 0 < m ∧ m ∉ L ∧ m.Coprime (L.getLastD 0) ∧
      ∃ j, j + 1 < L.length ∧ 1 < m.gcd (L.getD j 0)}
  obtain ⟨hp, hf, hc, j, hj, hg⟩ := hx
  have h : x ∈ S := ⟨hp, hf, hc, j.val, hj, hg⟩
  refine le_antisymm (Nat.sInf_le h) ?_
  by_contra! hh
  obtain ⟨h1,h2,h3,k,hk,h4⟩ := Nat.sInf_mem (s := S) ⟨x, h⟩
  exact hmin ⟨sInf S, hh⟩ ⟨h1,h2,h3,⟨k,by omega⟩,hk,h4⟩

theorem firstTerms : terms 12 = [1,2,3,4,9,8,15,14,5,6,7,10] := by
  have t3 : terms 3 = [1,2,3] := rfl
  have t4 : terms 4 = [1,2,3,4] := by
    rw [terms, t3, choice_eq (x := 4) (by decide) (by decide) (by decide)]
    rfl
  have t5 : terms 5 = [1,2,3,4,9] := by
    rw [terms, t4, choice_eq (x := 9) (by decide) (by decide) (by decide)]
    rfl
  have t6 : terms 6 = [1,2,3,4,9,8] := by
    rw [terms, t5, choice_eq (x := 8) (by decide) (by decide) (by decide)]
    rfl
  have t7 : terms 7 = [1,2,3,4,9,8,15] := by
    rw [terms, t6, choice_eq (x := 15) (by decide) (by decide) (by decide)]
    rfl
  have t8 : terms 8 = [1,2,3,4,9,8,15,14] := by
    rw [terms, t7, choice_eq (x := 14) (by decide) (by decide) (by decide)]
    rfl
  have t9 : terms 9 = [1,2,3,4,9,8,15,14,5] := by
    rw [terms, t8, choice_eq (x := 5) (by decide) (by decide) (by decide)]
    rfl
  have t10 : terms 10 = [1,2,3,4,9,8,15,14,5,6] := by
    rw [terms, t9, choice_eq (x := 6) (by decide) (by decide) (by decide)]
    rfl
  have t11 : terms 11 = [1,2,3,4,9,8,15,14,5,6,7] := by
    rw [terms, t10, choice_eq (x := 7) (by decide) (by decide) (by decide)]
    rfl
  have t12 : terms 12 = [1,2,3,4,9,8,15,14,5,6,7,10] := by
    rw [terms, t11, choice_eq (x := 10) (by decide) (by decide) (by decide)]
    rfl
  exact t12

theorem index_val {k x : ℕ} (hk : 0 < k) (he : a k = x) : w x = (k : ℤ) := by
  have hex : ∃ i, 1 ≤ i ∧ a i = x := ⟨k,hk,he⟩
  rw [w, dif_pos hex, injective ((Nat.find_spec hex).2.trans he.symm)]

theorem prime_w {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    w p < w q := by
  obtain ⟨i,hi,hip⟩ := prime_appears hp
  obtain ⟨j,hj,hjq⟩ := prime_appears hq
  rw [index_val hi hip, index_val hj hjq]
  exact_mod_cast prime_order hp hq hpq hi hj hip hjq

theorem initial :
    (∀ m, 1 ≤ m → m ≤ 10 → ((∀ j, 1 ≤ j → j < m → w j < w m) ↔
       (m = 1 ∨ m = 4 ∨ m = 6 ∨ m = 10 ∨ Nat.Prime m))) ∧
    ∀ j, 1 ≤ j → j ≤ 10 → w j < w 11 := by
  have tab (k : ℕ) (hk : k < 12) :
      a (k+1) = ([1,2,3,4,9,8,15,14,5,6,7,10] : List ℕ).getD k 0 := by
    rw [← firstTerms, entry hk]
  have h1 : w 1 = 1 := index_val (by decide : 0 < 0+1) (tab 0 (by decide))
  have h2 : w 2 = 2 := index_val (by decide : 0 < 1+1) (tab 1 (by decide))
  have h3 : w 3 = 3 := index_val (by decide : 0 < 2+1) (tab 2 (by decide))
  have h4 : w 4 = 4 := index_val (by decide : 0 < 3+1) (tab 3 (by decide))
  have h5 : w 5 = 9 := index_val (by decide : 0 < 8+1) (tab 8 (by decide))
  have h6 : w 6 = 10 := index_val (by decide : 0 < 9+1) (tab 9 (by decide))
  have h7 : w 7 = 11 := index_val (by decide : 0 < 10+1) (tab 10 (by decide))
  have h8 : w 8 = 6 := index_val (by decide : 0 < 5+1) (tab 5 (by decide))
  have h9 : w 9 = 5 := index_val (by decide : 0 < 4+1) (tab 4 (by decide))
  have h10 : w 10 = 12 := index_val (by decide : 0 < 11+1) (tab 11 (by decide))
  obtain ⟨n,hn,hn11⟩ := prime_appears (by decide : Nat.Prime 11)
  have h11 : 12 < w 11 := by
    rw [index_val hn hn11]
    have : 12 < n := by
      by_contra! h
      have hh := mem_iff.mpr ⟨n,hn,h,hn11⟩
      rw [firstTerms] at hh
      simp at hh
    omega
  have hpos (j : ℕ) (hj : 1 ≤ j) (hjt : j ≤ 10) : w j < w 11 := by
    interval_cases j <;> omega
  refine ⟨?_,hpos⟩
  intro m hm hmt
  interval_cases m
  · exact iff_of_true (by intro j hj hjm; omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j; omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)
  · constructor
    · intro h
      have := h 7 (by decide) (by decide)
      omega
    · intro h
      exact absurd h (by decide)
  · constructor
    · intro h
      have := h 7 (by decide) (by decide)
      omega
    · intro h
      exact absurd h (by decide)
  · exact iff_of_true (by intro j hj hjm; interval_cases j <;> omega) (by decide)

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

-- The prime gap containing m, with the upper bound from Bertrand.
theorem gap {m : ℕ} (hm : 10 < m) (hn : ¬ m.Prime) :
    ∃ p, p.Prime ∧ 11 ≤ p ∧ p < m ∧ m < 2*p ∧
      (∀ q : ℕ, q.Prime → q ≤ m → q ≤ p) := by
  let S := (Finset.range (m+1)).filter Nat.Prime
  have mem : ∀ q : ℕ, q.Prime → q ≤ m → q ∈ S := by
    intro q hq h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩
  have hS : S.Nonempty := ⟨11,mem 11 (by decide) hm⟩
  let p := S.max' hS
  have hmax : ∀ q : ℕ, q.Prime → q ≤ m → q ≤ p :=
    fun q hq h => Finset.le_max' S q (mem q hq h)
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  have hle : p < m+1 := Finset.mem_range.mp hb
  have hne : p ≠ m := fun e => hn (e ▸ hp : Nat.Prime m)
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  have := hmax q hq (by omega)
  exact ⟨p,hp,hmax 11 (by decide) hm,by omega,by omega,hmax⟩

def Cmp (x : ℕ) : Prop := 1 < x ∧ ¬ x.Prime

def Covered (m : ℕ) : Prop := ∃ p, Nat.Prime p ∧ p < m ∧ w m < w p

def Good (x y : ℕ) : Prop :=
  y < 4*x ∧ (¬ 2 ∣ x → 4*y < 5*x) ∧ (2 ∣ x → ¬ 3 ∣ x → 100*y < 246*x)

def FiniteClaim : Prop :=
  (∀ n, 0 < n → a n ≤ 500000 → Cmp (a n) → Good (a n) (a (n + 1))) ∧
  ∀ m, 10 < m → m ≤ 500000 → ¬ Nat.Prime m → Covered m

theorem finish (bound : ∀ m, 10 < m → ¬ Nat.Prime m → Covered m) :
    ∀ m : ℕ, 1 ≤ m →
    ((∀ j : ℕ, 1 ≤ j → j < m → w j < w m) ↔
      (m = 1 ∨ m = 4 ∨ m = 6 ∨ m = 10 ∨ m.Prime)) := by
  intro m hm
  by_cases h : m ≤ 10
  · exact initial.1 m hm h
  constructor
  · intro hrec
    by_cases hp : m.Prime
    · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
    obtain ⟨p,hp,hpm,hw⟩ := bound m (by omega) hp
    exact absurd (hrec p hp.pos hpm) (not_lt_of_ge hw.le)
  · intro hs j hj hjm
    have hp : m.Prime := by
      rcases hs with e | e | e | e | hp
      · omega
      · omega
      · omega
      · omega
      · exact hp
    by_cases hsmall : j ≤ 10
    · have hb := initial.2 j hj hsmall
      by_cases he : m = 11
      · subst m
        exact hb
      exact lt_trans hb (prime_w (by decide) hp (by omega))
    by_cases hprime : j.Prime
    · exact prime_w hprime hp hjm
    obtain ⟨p,hpp,hpj,hw⟩ := bound j (by omega) hprime
    exact lt_trans hw (prime_w hpp hp (by omega))

end Greedy373

/-! ## Explicit estimates from signed sums of log factorials -/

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

def scale (x : ℝ) : ℝ := (x / 500000) ^ (1/20:ℝ)
def exceptional (x : ℝ) : ℝ := 1050 * scale x ^ 14

theorem scale_ge {x : ℝ} (hx : 500000 ≤ x) : 1 ≤ scale x :=
  Real.one_le_rpow (by linarith : 1 ≤ x/500000) (by norm_num)

theorem scale_pow {x : ℝ} (hx : 500000 ≤ x) : 500000 * scale x ^ 20 = x := by
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x/500000)]
  norm_num
  ring

theorem log_lo {x : ℝ} (hx : 500000 ≤ x) : 13 ≤ log x := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^5*5^6)
    (show (2:ℝ)^5*5^6 ≤ x by norm_num; linarith)
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9, log5.1]

theorem log_hi {x : ℝ} (hx : 500000 ≤ x) : log x ≤ 14 * scale x ^ 6 := by
  have hp := scale_ge hx
  have hp0 : 0 < scale x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < scale x ^ 6 by positivity)
  rw [log_pow] at h
  have he : log x = log (2^5*5^6) + 20 * log (scale x) := by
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

theorem many {x : ℝ} (hx : 500000 ≤ x) :
    2 * exceptional x < (#(band (0.82*x) x) : ℝ) := by
  have h0 : 0 < x := by linarith
  have h : theta x - theta (0.82*x) ≤ #(band (0.82*x) x) * log x := by
    rw [← band_sum (by linarith : 0.82*x ≤ x), ← nsmul_eq_mul, ← Finset.sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨_,hl,hu⟩ := (mem_band (by positivity) h0.le).mp hp
    exact log_le_log (by linarith) hu
  have hm : 0.06*x < #(band (0.82*x) x) * log x := by
    linarith [theta_low hx, theta_high (show 400000 ≤ 0.82*x by linarith)]
  have he : 2 * exceptional x * log x ≤ 0.06*x := by
    have hs := scale_ge hx
    calc
      _ ≤ 2 * (1050 * scale x ^ 14) * (14 * scale x ^ 6) := by
        unfold exceptional
        exact mul_le_mul_of_nonneg_left (log_hi hx) (by positivity)
      _ = 29400 * scale x ^ 20 := by ring
      _ ≤ 0.06*x := by nlinarith [scale_pow hx]
  exact lt_of_mul_lt_mul_right (he.trans_lt hm) (by linarith [log_lo hx])

theorem few {x : ℝ} (hx : 500000 ≤ x) :
    #(band (2.46*x) (4*x)) * (1.1 * √(log x)) ≤ 0.612*x := by
  have h0 : 0 < x := by linarith
  have h : #(band (2.46*x) (4*x)) * log x ≤ theta (4*x) - theta (2.46*x) := by
    rw [← band_sum (by linarith : 2.46*x ≤ 4*x), ← nsmul_eq_mul, ← Finset.sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨_,hl,_⟩ := (mem_band (by positivity) (by positivity)).mp hp
    exact log_le_log h0 (by linarith)
  have hm : #(band (2.46*x) (4*x)) * log x ≤ 2*x := by
    linarith [theta_low (show 500000 ≤ 2.46*x by linarith),
      theta_high (show 400000 ≤ 4*x by linarith)]
  have hl := log_lo hx
  have hs : 3.6 ≤ √(log x) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have he : 3.6 * √(log x) ≤ log x := by nlinarith [sq_sqrt (show 0 ≤ log x by linarith)]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (#(band (2.46*x) (4*x))))]

end
end Prime373

/-! ## Counting a residue class and sieving the progression -/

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

def small : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47}

theorem mem_small : ∀ p < 49, 3 < p → Nat.Prime p → p ∈ small := by decide +kernel
theorem primes_small : ∀ p ∈ small, Nat.Prime p := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem C_bound {P : Finset ℕ} (h : ∀ p ∈ P, Nat.Prime p ∧ 3 < p) : C P ≤ 1.13 := by
  have hx : C small ≤ 1.1064 := by norm_num [C, small, wt]
  have he : C (P.filter fun p ↦ p < 49) ≤ C small := by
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
  have hg := C_tail (P := P.filter fun p ↦ ¬p < 49) (by decide : 3 ≤ 49)
    (fun p hp ↦ le_of_not_gt (mem_filter.mp hp).2)
  have h0 : 0 ≤ C (P.filter fun p ↦ ¬p < 49) := by
    unfold C
    apply Finset.prod_nonneg
    intro p hp
    have ht := wt_pos (h p (mem_filter.mp hp).1).1
    positivity
  rw [C, ← prod_filter_mul_prod_filter_not P (fun p ↦ p < 49) (fun t ↦ 1 + wt t / t)]
  exact (mul_le_mul (he.trans hx) hg h0 (by norm_num)).trans (by norm_num)

end
end Sieve373

/-! ## Pointwise and mean estimates for the inverse density -/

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

theorem extreme {x : ℝ} (hx : 500000 ≤ x) (P U : Finset ℕ)
    (h0 : ∀ p ∈ P ∪ U, Nat.Prime p) (h1 : ∀ p ∈ U, p ≤ 19)
    (h2 : ∀ p ∈ P, p ∉ U → 19 ≤ p) (h3 : (den P:ℝ) ≤ x) (A B : ℝ)
    (ha : 0 < A) (hb : 0 < B) (har : R U ≤ A) (hbr : 2^#U ≤ B)
    (has : (R U * (19/18))^20 * 500000 ≤ A^20 * (den U:ℝ) * 19)
    (hbs : ((2:ℝ)^#U * 2)^4 * 500000 ≤ B^4 * (den U:ℝ) * 19) :
    R P ≤ A * scale x ∧ (2:ℝ)^#P ≤ B * scale x ^ 5 := by
  have h0' (p : ℕ) (h : p ∈ P ∪ U) := wt_pos (h0 p h)
  have h : R P * (19/18)^#U ≤ R U * (19/18)^#P := by
    refine prod_order P U (fun p ↦ 1 + wt p) _ (by norm_num)
      (fun p h ↦ by linarith [h0' p h]) ?_ ?_
    · intro p hp hu
      have hge : (19:ℝ) ≤ p := by exact_mod_cast h2 p hp hu
      have hh : 0 < (p:ℝ) - 1 := by linarith
      unfold wt
      field_simp
      linarith
    · intro p hp _
      have hle : (p:ℝ) ≤ 19 := by exact_mod_cast h1 p hp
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
      apply le_of_mul_le_mul_right _ (show 0 < (19/18 : ℝ)^#U by positivity)
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk)
        (zero_le_one.trans hru))
    exact ⟨(he.trans har).trans (le_mul_of_one_le_right ha.le hs),
      ((pow_le_pow_right₀ (by norm_num) hk).trans hbr).trans
         (le_mul_of_one_le_right hb.le (one_le_pow₀ hs))⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hk
  have hn' : #P = #U + (n+1) := by omega
  have hd := (primorial_ge P U 19 (by decide) h1 h2 (n+1) hn').trans h3
  norm_num only [Nat.cast_ofNat] at hd
  rw [pow_succ, mul_comm ((19:ℝ)^n), ← mul_assoc] at hd
  have hpu : R P ≤ R U * (19/18) * (19/18)^n := by
    rw [hn', pow_add, pow_succ] at h
    apply le_of_mul_le_mul_right _ (show 0 < (19/18 : ℝ)^#U by positivity)
    exact h.trans_eq (by ring)
  have he : 0 ≤ R P := zero_le_one.trans hrp
  have hz : 0 ≤ scale x := zero_le_one.trans hs
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
    have hy : (R U * (19/18))^20 * 500000 * ((19/18:ℝ)^20)^n ≤ A^20 * x := by
      refine le_trans (mul_le_mul has (pow_le_pow_left₀ (by positivity) (by norm_num : (19/18:ℝ)^20 ≤ 19) n)
        (by positivity) (by positivity)) ?_
      linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ A^20 by positivity)]
    refine (pow_le_pow_left₀ he hpu 20).trans ?_
    rw [mul_pow, mul_pow A, ← pow_mul, mul_comm n, pow_mul]
    nlinarith only [hy, congrArg (fun t ↦ A^20*t) (scale_pow hx)]
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    have hy : ((2:ℝ)^#U * 2)^4 * 500000 * ((2:ℝ)^4)^n ≤ B^4 * x := by
      refine le_trans (mul_le_mul hbs (pow_le_pow_left₀ (by positivity) (by norm_num : (2:ℝ)^4 ≤ 19) n)
        (by positivity) (by positivity)) ?_
      linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ B^4 by positivity)]
    rw [hn', pow_add, pow_succ (2:ℝ) n, mul_comm ((2:ℝ)^n), ← mul_assoc, mul_pow, mul_pow B,
      ← pow_mul, mul_comm n, pow_mul, ← pow_mul (scale x), show (5:ℕ)*4=20 by decide]
    nlinarith only [hy, congrArg (fun t ↦ B^4*t) (scale_pow hx)]

end
end Sieve373

namespace Sieve373
open Real Prime373 Finset
noncomputable section

def s2 : Finset ℕ := {3,5,7,11,13,17}
def s3 : Finset ℕ := {5,7,11,13,17}
def s0 : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}

set_option maxHeartbeats 1000000 in
theorem extreme2 {x : ℝ} (hx : 500000 ≤ x) {n : ℕ} (hn : 0 < n) (hne : (n:ℝ) ≤ x) :
    R (Factors 2 n) ≤ 2.8 * scale x ∧ (2:ℝ)^#(Factors 2 n) ≤ 74 * scale x ^ 5 := by
  refine extreme hx (Factors 2 n) s2 ?_ (by decide) ?_
    ((Nat.cast_le.mpr (factors_den 2 n hn)).trans hne) 2.8 74 (by norm_num) (by norm_num)
    (by norm_num [R,s2,wt]) (by norm_num [s2]) (by norm_num [den,R,wt,s2]) (by norm_num [den,s2])
  · intro p h
    exact (mem_union.mp h).elim (fun hp ↦ ((factors_iff hn).mp hp).1)
      ((by decide : ∀ p ∈ s2, Nat.Prime p) p)
  · intro p h he
    obtain ⟨hp,_,hs⟩ := (factors_iff hn).mp h
    exact le_of_not_gt fun hl ↦
      he ((by decide : ∀ p < 19, Nat.Prime p → 2 < p → p ∈ s2) p hl hp hs)

set_option maxHeartbeats 1000000 in
theorem extreme3 {x : ℝ} (hx : 500000 ≤ x) {n : ℕ} (hn : 0 < n) (hne : (n:ℝ) ≤ x) :
    R (Factors 3 n) ≤ 1.85 * scale x ∧ (2:ℝ)^#(Factors 3 n) ≤ 48 * scale x ^ 5 := by
  refine extreme hx (Factors 3 n) s3 ?_ (by decide) ?_
    ((Nat.cast_le.mpr (factors_den 3 n hn)).trans hne) 1.85 48 (by norm_num) (by norm_num)
    (by norm_num [R,s3,wt]) (by norm_num [s3]) (by norm_num [den,R,wt,s3]) (by norm_num [den,s3])
  · intro p h
    exact (mem_union.mp h).elim (fun hp ↦ ((factors_iff hn).mp hp).1)
      ((by decide : ∀ p ∈ s3, Nat.Prime p) p)
  · intro p h he
    obtain ⟨hp,_,hs⟩ := (factors_iff hn).mp h
    exact le_of_not_gt fun hl ↦
      he ((by decide : ∀ p < 19, Nat.Prime p → 3 < p → p ∈ s3) p hl hp hs)

theorem manycolors {x : ℝ} (hx : 500000 ≤ x) {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : (den P:ℝ) ≤ 4*x^2) : (2:ℝ)^#P ≤ 2048 * scale x ^ 14 := by
  have hs := scale_ge hx
  rcases le_or_gt #P 11 with hk | hk
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
      (by linarith [one_le_pow₀ hs (n:=14)])
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  have hl : ∀ p ∈ P, p ∉ s0 → 37 ≤ p := by
    intro p h he
    exact le_of_not_gt fun hl ↦ he
      ((by decide +kernel : ∀ p < 37, Nat.Prime p → p ∈ s0) p hl (hp p h))
  have he := (primorial_ge P s0 37 (by decide) (by decide) hl (n+1)
    (by rw [show #s0 = 11 by decide]; omega)).trans hd
  rw [show den s0 = 200560490130 by decide +kernel] at he
  norm_num only [Nat.cast_ofNat] at he
  rw [pow_succ, ← scale_pow hx] at he
  have hz : 0 ≤ scale x := by linarith
  have hu : 7.4 * 37^n ≤ scale x ^ 40 := by
    nlinarith only [he, show 0 ≤ (37:ℝ)^n by positivity]
  have hg : 2 * (2:ℝ)^n ≤ scale x ^ 14 := by
    apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
    have hi := pow_le_pow_left₀ (by positivity) hu 7
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, ← pow_mul (scale x)] at hi
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, ← pow_mul (scale x)]
    exact le_trans (mul_le_mul (by norm_num : (2:ℝ)^20 ≤ 7.4^7)
      (pow_le_pow_left₀ (by positivity) (by norm_num : (2:ℝ)^20 ≤ 37^7) n)
      (by positivity) (by positivity)) hi
  rw [hn, pow_add]
  norm_num
  linarith

theorem primeerrors {x : ℕ} (hx : 500000 ≤ (x:ℝ)) :
    (#x.primeFactors : ℝ) ≤ 26 * scale x ^ 14 := by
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
  have hm := pow_le_pow_right₀ hs (by decide : 6 ≤ 14)
  nlinarith [log_hi hx, log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) #x.primeFactors,
    one_le_pow₀ hs (n:=14)]

end
end Sieve373

namespace Sieve373
open Real Prime373 Finset
noncomputable section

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

theorem R_square (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p) :
    (R P)^2 ≤ 2*(#P:ℝ)+1 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
  rcases P.eq_empty_or_nonempty with he | he
  · simp [he,R]
  let p := P.max' he
  have h := odd_spread hp he
  have hm : p ∈ P := max'_mem P he
  have hi := ih (P.erase p) (erase_ssubset hm) fun i h ↦ hp i (mem_of_mem_erase h)
  have hc : (#(P.erase p):ℝ)+1 = #P := by exact_mod_cast card_erase_add_one hm
  have hh : 2*(#P:ℝ)+1 ≤ p := by exact_mod_cast h
  have hk : (1:ℝ) ≤ #P := by exact_mod_cast card_pos.mpr he
  have hgt : 0 < (p:ℝ)-1 := by linarith
  have hr : R P = p / ((p:ℝ)-1) * R (P.erase p) := by
    rw [← wt_val (hp p hm).1, R, R, mul_prod_erase P (fun u ↦ 1 + wt u) hm]
  rw [hr,mul_pow]
  calc
    _ ≤ ((2*(#P:ℝ)+1)/(2*(#P:ℝ)))^2 * (2*(#P:ℝ)-1) := by
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (by linarith) (sq_nonneg _) (sq_nonneg _)
      exact (div_le_div_iff₀ hgt (by positivity)).mpr (by nlinarith)
    _ ≤ _ := by
      have : 0 < (#P:ℝ) := by linarith
      field_simp
      nlinarith

theorem R_log {x : ℝ} (hx : 500000 ≤ x) {n : ℕ} (hn : 0 < n) (hne : (n:ℝ) ≤ x) :
    R (Factors 2 n) ≤ 1.1 * √(log x) := by
  let P := Factors 2 n
  have hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p :=
    fun p h ↦ ⟨((factors_iff hn).mp h).1,((factors_iff hn).mp h).2.2⟩
  have hl := log_lo hx
  have hh : 2*(#P:ℝ)+1 ≤ 1.21*log x := by
    rcases le_or_gt #P 3 with hk | hk
    · have h' : (#P:ℝ) ≤ 3 := by exact_mod_cast hk
      linarith
    obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le (show 3 ≤ #P by omega)
    let U : Finset ℕ := {3,5,7}
    have hu : ∀ p ∈ P, p ∉ U → 9 ≤ p := by
      intro p hm he
      exact le_of_not_gt fun h ↦ he
        ((by decide : ∀ p < 9, Nat.Prime p → 2 < p → p ∈ U) p h (hp p hm).1 (hp p hm).2)
    have h1 := primorial_ge P U 9 (by decide) (by decide) hu k
      (by rw [show #U = 3 by decide]; exact hk')
    have h2 : (den P:ℝ) ≤ x := (Nat.cast_le.mpr (factors_den 2 n hn)).trans hne
    have h3 := h1.trans h2
    rw [show den U = 105 by decide] at h3
    norm_num only [Nat.cast_ofNat] at h3
    have h4 := log_le_log (by positivity) h3
    rw [log_mul (by norm_num) (by positivity), log_pow, show (9:ℝ)=3^2 by norm_num, log_pow] at h4
    have h5 : log 105 = log 3 + log 5 + log 7 := by
      rw [show (105:ℝ) = 3*5*7 by norm_num, log_mul (by norm_num) (by norm_num),
        log_mul (by norm_num) (by norm_num)]
    rw [hk']
    push_cast at *
    nlinarith [log_three_gt_d9,log5.1,log7.1,Nat.cast_nonneg (α:=ℝ) k]
  have hs := sq_sqrt (show 0 ≤ log x by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  exact (R_square P hp).trans (by nlinarith)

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
    ∑ n ∈ S, cost 3 n ≤ 1.13 * (((X:ℝ)-a)/q + 1 + log X) := by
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

theorem disc {x : ℝ} (hx : 500000 ≤ x) : 1 + log x ≤ 0.00004*x := by
  have hs := scale_ge hx
  have he := pow_le_pow_right₀ hs (by decide : 6 ≤ 20)
  linarith [log_hi hx,one_le_pow₀ hs (n:=6),scale_pow hx]

theorem charge1 {X : ℕ} {S : Finset ℕ} (hx : 500000 ≤ (X:ℝ))
    (hs : ∀ n ∈ S, 0.8*(X:ℝ) < n ∧ n < X)
    (gap : ∀ n ∈ S, ∀ m ∈ S, n < m → n + 6 ≤ m) :
    ∑ n ∈ S, (cost 2 n + 0.1) ≤ 0.093 * X := by
  have hx' : 0 < (X:ℝ) := by linarith
  have h0 : 0 ≤ 0.8*(X:ℝ) := by positivity
  have h1 : 0.8*(X:ℝ) ≤ X := by linarith
  let T := strip (0.8*X) X 1 0
  have hs' : S ⊆ T := fun n h ↦ in_strip.mpr
    ⟨(hs n h).1,Nat.cast_lt.mpr (hs n h).2,Nat.modEq_one⟩
  have hn (n) (h : n ∈ T) : 0 < n := by exact_mod_cast h0.trans_lt (in_strip.mp h).1
  have hu := spread S (by decide : 0 < 6) h1
    (fun n h ↦ ⟨(hs n h).1.le,Nat.cast_le.mpr (hs n h).2.le⟩) gap
  have hl := (abs_le.mp (strip_count (r:=0) h0 h1 (by decide : 0 < 1))).1
  have hm := mean3 (S:=T) (r:=0) (by decide : 0 < 1) (by decide) h0 h1
    fun n h ↦ ⟨(in_strip.mp h).1, (Nat.cast_lt.mp (in_strip.mp h).2.1).le, Nat.modEq_one⟩
  have he : ∑ n ∈ S, (cost 3 n - 1) ≤ ∑ n ∈ T, (cost 3 n - 1) :=
    sum_le_sum_of_subset_of_nonneg hs' fun n h _ ↦ sub_nonneg.mpr (basic (hn n h))
  refine (sum_le_sum (g := fun n ↦ 1.5 * (cost 3 n - 1) + 1.6)
    (fun n h ↦ by linarith [cost23 (hn n (hs' h))])).trans ?_
  rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  rw [sum_sub_distrib (s:=T),sum_const,nsmul_eq_mul] at he
  change -1 ≤ (#T:ℝ) - _ at hl
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hl hu hm
  linarith [disc hx]

theorem class_charge {X r : ℕ} {a : ℝ} {S : Finset ℕ} (hx : 500000 ≤ (X:ℝ))
    (ha : 0 ≤ a) (hab : a ≤ X)
    (hs : ∀ n ∈ S, a < n ∧ n ≤ X ∧ Nat.ModEq 6 n r) :
    ∑ n ∈ S, (cost 3 n + 0.03) ≤ 1.16 * ((X:ℝ)-a)/6 + 0.00005*X := by
  have hu := same_mod (S:=S) (r:=r) (by decide : 0 < 6) hab
    fun n h ↦ ⟨(hs n h).1.le,Nat.cast_le.mpr (hs n h).2.1,(hs n h).2.2⟩
  have hm := mean3 (by decide : 0 < 6) (by decide) ha hab hs
  rw [sum_add_distrib, sum_const,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat] at hu hm
  linarith [disc hx]

theorem charge2 {X : ℕ} {S : Finset ℕ} (hx : 500000 ≤ (X:ℝ))
    (hs : ∀ n ∈ S, 1.25/2.46*(X:ℝ) < n ∧ n < X ∧ 2 ∣ n ∧ ¬ 3 ∣ n) :
    ∑ n ∈ S, (cost 3 n + 0.03) ≤ 0.191 * X := by
  have h0 : 0 ≤ 1.25/2.46*(X:ℝ) := by positivity
  have h1 : 1.25/2.46*(X:ℝ) ≤ X := by linarith
  have h2 := class_charge (S:=S.filter fun n ↦ n%6=2) (r:=2) hx h0 h1 fun n h ↦ by
    obtain ⟨hn,he⟩ := mem_filter.mp h
    exact ⟨(hs n hn).1,(hs n hn).2.1.le,he⟩
  have h4 := class_charge (S:=S.filter fun n ↦ ¬n%6=2) (r:=4) hx h0 h1 fun n h ↦ by
    obtain ⟨hn,he⟩ := mem_filter.mp h
    obtain ⟨hl,hu,he',hd⟩ := hs n hn
    exact ⟨hl,hu.le,show n%6=4 by omega⟩
  rw [← sum_filter_add_sum_filter_not S (fun n ↦ n%6=2)]
  linarith

theorem charge3 {X : ℕ} {S : Finset ℕ} (hx : 500000 ≤ (X:ℝ))
    (hs : ∀ n ∈ S, 2.46/4*(X:ℝ) < n ∧ n < X ∧ 6 ∣ n) :
    ∑ n ∈ S, (cost 2 n + 0.1) ≤ 0.116 * X := by
  have h0 : 0 ≤ 2.46/4*(X:ℝ) := by positivity
  have h1 : 2.46/4*(X:ℝ) ≤ X := by linarith
  have hu := same_mod (S:=S) (r:=0) (by decide : 0 < 6) h1 fun n h ↦
    ⟨(hs n h).1.le,Nat.cast_le.mpr (hs n h).2.1.le,Nat.modEq_zero_iff_dvd.mpr (hs n h).2.2⟩
  have hm := mean3 (S:=S) (r:=0) (by decide : 0 < 6) (by decide) h0 h1 fun n h ↦
    ⟨(hs n h).1,(hs n h).2.1.le,Nat.modEq_zero_iff_dvd.mpr (hs n h).2.2⟩
  refine (sum_le_sum (g := fun n ↦ 1.5 * cost 3 n + 0.1)
    (fun n h ↦ add_le_add (cost23 (by exact_mod_cast h0.trans_lt (hs n h).1)) le_rfl)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat] at hu hm
  linarith [disc hx]

end
end Sieve373

/-! ## Charging disjoint subintervals in order of increasing cost -/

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

/-! ## Active factors and the coloring bound -/

namespace Greedy373
open OMA.S_oeis_a373789 Finset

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

/-! ## Counting runs, charging the three progressions, and induction -/

namespace Greedy373
open OMA.S_oeis_a373789 Finset Prime373 Sieve373
noncomputable section

structure Prefix (x k : ℕ) : Prop where
  large : 500000 ≤ x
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
    (#((rare x k).filter fun i ↦ ¬(a i).Prime):ℝ) * 2 ≤ 2048 * scale x ^ 14 := by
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
  have hx : 500000 ≤ (x:ℝ) := by exact_mod_cast p.large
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
    exact_mod_cast (Nat.le_of_dvd hne (Nat.prod_primeFactors_dvd _)).trans (hu i hi)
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
  have hx : 500000 ≤ (x:ℝ) := by exact_mod_cast p.large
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
open OMA.S_oeis_a373789 Finset Prime373
noncomputable section

def first (p : ℕ) : ℕ := if h : p.Prime then Nat.find (prime_factor_appears h) else 0

theorem first_fact {r : ℕ} (hr : r.Prime) : 0 < first r ∧ r ∣ a (first r) := by
  rw [first, dif_pos hr]
  exact Nat.find_spec (prime_factor_appears hr)

theorem first_le {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (hd : r ∣ a n) : first r ≤ n := by
  rw [first, dif_pos hr]
  exact Nat.find_min' (prime_factor_appears hr) ⟨hn,hd⟩

theorem first_lt {r u : ℕ} (hr : r.Prime) (hu : u.Prime) (hlt : r < u) :
    first r < first u := by
  obtain ⟨hn,hd⟩ := first_fact hu
  obtain ⟨i,hi,hij,hd⟩ := factor_order hr hu hlt hn hd
  exact (first_le hr hi hd).trans_lt hij

theorem first_window {r j : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hj : 0 < j) (he : a j = r) :
    first r + 2 ≤ j ∧ 2*r ≤ a (first r) ∧ a (first r + 2) ≤ r := by
  obtain ⟨i,hi,hij,hdi⟩ := factor_before_prime hr hr3 hj he
  have ht : first r + 2 ≤ j := by have := first_le hr hi hdi; omega
  obtain ⟨hn,hd⟩ := first_fact hr
  have hu := index_gt_three hr3 hn hd
  have hf (v : ℕ) (_ : 0 < v) (hv : v < first r + 2) : a v ≠ r :=
    fun e ↦ (show v ≠ j by omega) (injective (e.trans he.symm))
  have hc : ¬r ∣ a (first r+2-1) := fun h ↦ not_prev_dvd hr hn h hd
  have hel := prime_eligible hr hn (le_refl (first r+2)) hd hc hf
  refine ⟨ht,?_,minimal (by omega) hel⟩
  obtain ⟨d,hd⟩ := hd
  have hh := pos hn
  have he := hf (first r) hn (by omega)
  have h2 : 2 ≤ d := by
    by_contra! h
    interval_cases d <;> simp_all
  rw [hd,mul_comm r]
  exact Nat.mul_le_mul_right _ h2

theorem first_rare {x k r : ℕ} (p : Prefix x k) (hr : r.Prime)
    (hx : 82*x < 100*r) (hk : first r < k) (hh : 2*r ≤ a (first r)) :
    leader x (first r) ∈ rare x k := by
  obtain ⟨hn,hd⟩ := first_fact hr
  have ht : x < a (first r) := by omega
  have hu := high_index p.large hn ht
  apply exceptional_run p.large hn ht hk
  by_contra! h
  let i := first r - 1
  have hi : 1 < i := by dsimp [i]; omega
  have he : i + 1 = first r := by dsimp [i]; omega
  have hne := p.absent i (by omega) (by omega)
  have hle : a i < x := lt_of_le_of_ne h.1 hne
  have hg := p.ih i (by omega) (by omega) ⟨bigger hi,h.2⟩ hle
  rw [he] at hg
  obtain ⟨d,hd⟩ := hd
  have h2 : 2 ≤ d := by
    by_contra! h
    interval_cases d <;> simp at hd <;> omega
  have hu (q : ℕ) (hq : q.Prime) (hi' : q ∣ a i) : ¬ q ∣ d := by
    intro he'
    have := dvd_mul_of_dvd_right he' r
    rw [← hd,← he] at this
    exact not_prev_dvd hq (by omega) this hi'
  obtain ⟨hb,ho,heven⟩ := hg
  by_cases he' : 2 ∣ a i
  · have hout := hu 2 Nat.prime_two he'
    by_cases hs : 3 ∣ a i
    · have ht := hu 3 (by decide) hs
      have hm := Nat.mul_le_mul_left r (show 5 ≤ d by omega)
      omega
    · have hm := Nat.mul_le_mul_left r (show 3 ≤ d by omega)
      have := heven he' hs
      omega
  · have := ho he'
    omega

theorem first_leader_inj {x k p : ℕ} (h : Prefix x k) (hp : p.Prime) (hk : 0 < k)
    (he : a k = p) (hm : ∀ q, Nat.Prime q → q ≤ x → q ≤ p) :
    #(band (0.82*x) x) ≤ #(rare x k)*2 := by
  let S := band (0.82*x) x
  have hx : 500000 ≤ (x:ℝ) := by exact_mod_cast h.large
  have hw (r : ℕ) (hr : r ∈ S) :
      r.Prime ∧ leader x (first r) ∈ rare x k ∧ x < a (first r) ∧ a (first r+2) ≤ x := by
    obtain ⟨ht,hl,hu⟩ := (mem_band (by positivity) (by positivity)).mp hr
    have h0 : 82*x < 100*r := by
      exact_mod_cast (show (82:ℝ)*x < 100*r by linarith)
    have hr3 : 3 < r := by have := h.large; omega
    have hrx : r ≤ x := by exact_mod_cast hu
    have hrp := hm r ht hrx
    obtain ⟨j,hj,hrj⟩ := prime_appears ht
    have hjk : j ≤ k := by
      rcases hrp.eq_or_lt with h|h
      · exact (injective (hrj.trans (h.trans he.symm))).le
      · exact (prime_order ht hp h hj hk hrj he).le
    obtain ⟨hj',hb,hc⟩ := first_window ht hr3 hj hrj
    exact ⟨ht,first_rare h ht h0 (by omega) hb,by omega,hc.trans hrx⟩
  have sep {r s : ℕ} (hr : r ∈ S) (hs : s ∈ S) (hrs : r < s)
      (heq : leader x (first r) = leader x (first s)) (hmod : first r%2=first s%2) : False := by
    obtain ⟨h₁,_,h₂,hend⟩ := hw r hr
    obtain ⟨h₃,_,h₄,_⟩ := hw s hs
    have hl := first_lt h₁ h₃ hrs
    have hu := (lead h.large (first_fact h₁).1 h₂).2.1
    have hg := (lead h.large (first_fact h₃).1 h₄).2.2.2 (first r + 2) (by omega) (by omega)
    omega
  rw [← card_range 2, ← card_product]
  refine card_le_card_of_injOn (fun r ↦ (leader x (first r),first r%2)) ?_ ?_
  · intro r hr
    exact mem_product.mpr ⟨(hw r hr).2.1,mem_range.mpr (Nat.mod_lt _ (by decide : 0<2))⟩
  · intro r hr s hs heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    exact le_antisymm (le_of_not_gt (fun h ↦ sep hs hr h h₁.symm h₂.symm))
      (le_of_not_gt (fun h ↦ sep hr hs h h₁ h₂))

def AllGood : Prop := ∀ n, 0 < n → Cmp (a n) → Good (a n) (a (n+1))

theorem covered_large (hg : AllGood) {x : ℕ} (hx : 500000 ≤ x) (hc : Cmp x) : Covered x := by
  obtain ⟨p,hp,_,hpx,_,hm⟩ := gap (by omega : 10 < x) hc.2
  obtain ⟨k,hk,he⟩ := prime_appears hp
  by_cases hs : ∃ i, 0 < i ∧ i < k ∧ a i = x
  · obtain ⟨i,hi,hik,he'⟩ := hs
    refine ⟨p,hp,hpx,?_⟩
    rw [index_val hi he',index_val hk he]
    exact_mod_cast hik
  have h : Prefix x k := ⟨hx,hc,fun i hi hk he ↦ hs ⟨i,hi,hk,he⟩,fun i hi _ hc _ ↦ hg i hi hc⟩
  have hm' : (#(band (0.82*x) x):ℝ) ≤ #(rare x k) * 2 := by
    exact_mod_cast first_leader_inj h hp hk he hm
  have hh := many (show 500000 ≤ (x:ℝ) by exact_mod_cast hx)
  exact False.elim (by linarith [rare_card h])

theorem conclude (h : FiniteClaim) (hg : AllGood) (m : ℕ) (hm : 10 < m) (hc : ¬ Nat.Prime m) :
    Covered m := by
  rcases le_total m 500000 with h₀|h₀
  · exact h.2 m hm h₀ hc
  · exact covered_large hg h₀ ⟨by omega,hc⟩

end
end Greedy373

namespace Greedy373
open OMA.S_oeis_a373789 Finset Prime373 Sieve373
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
open OMA.S_oeis_a373789 Finset Prime373 Sieve373
noncomputable section

theorem fee2 {x : ℝ} (h : 500000 ≤ x) :
    (2.8*scale x)*(exceptional x + (rounds (2.8*scale x) 0.1 + 1:ℝ)*(74*scale x^5)) ≤
    0.018*x := by
  have hs := scale_ge h
  have hj : (rounds (2.8*scale x) 0.1 + 1:ℝ) ≤ 28*scale x := by
    apply (rounds_hi (by linarith : 1 ≤ 2.8*scale x) (by norm_num : (0:ℝ) < 0.1)).trans
    rw [← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
    linarith
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 74*scale x^5)))
    (by positivity : 0 ≤ 2.8*scale x)).trans ?_
  unfold exceptional
  linarith only [scale_pow h, pow_le_pow_right₀ hs (by decide : 15 ≤ 20),
    pow_le_pow_right₀ hs (by decide : 7 ≤ 20), one_le_pow₀ hs (n:=20)]

theorem fee3 {x : ℝ} (h : 500000 ≤ x) :
    (1.85*scale x)*(exceptional x + (rounds (1.85*scale x) 0.03 + 1:ℝ)*(48*scale x^5)) ≤
    0.0093*x := by
  have hs := scale_ge h
  have hj : (rounds (1.85*scale x) 0.03 + 1:ℝ) ≤ 30*scale x^3 := by
    have hh : 3*scale x - 2 ≤ scale x ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (scale x-1)) (show 0 ≤ scale x+2 by linarith)]
    apply (rounds_hi (by linarith : 1 ≤ 1.85*scale x) (by norm_num : (0:ℝ) < 0.03)).trans
    rw [← le_sub_iff_add_le, div_le_iff₀ (by norm_num)]
    linarith
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 48*scale x^5)))
    (by positivity : 0 ≤ 1.85*scale x)).trans ?_
  unfold exceptional
  linarith only [scale_pow h, pow_le_pow_right₀ hs (by decide : 15 ≤ 20),
    pow_le_pow_right₀ hs (by decide : 9 ≤ 20), one_le_pow₀ hs (n:=20)]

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

theorem row1 {x k : ℕ} (p : Prefix x k) (hk : 0 < k) (he : a k = x) (hodd : ¬ 2 ∣ x) :
    4*a (k+1) < 5*x := by
  by_contra! h
  have hx : 500000 ≤ (x:ℝ) := by exact_mod_cast p.large
  have he' : 1.25*(x:ℝ) ≤ a (k+1) := by
    have h' : 5*(x:ℝ) ≤ 4*a (k+1) := by exact_mod_cast h
    linarith
  let B := lefts x k x (1.25*x) 2 0
  have ho (i) (hi : i ∈ B) : ¬ 2 ∣ a i := by
    obtain ⟨hi,_,_,_,ht,_⟩ := lefts_spec p hi
    exact not_prev_dvd Nat.prime_two hi (Nat.modEq_zero_iff_dvd.mp (in_strip.mp ht).2.2)
  have hc : ∑ i ∈ B, (cost 2 (a i)+0.1) ≤ 0.093*x := by
    rw [charge_eq]
    apply charge1 hx _ (odd_gap p le_rfl ho)
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,_,hl,ht,hg⟩ := lefts_spec p hi
    have h1 := (in_strip.mp ht).1
    have h2 : (4:ℝ)*a (i+1) < 5*a i := by exact_mod_cast hg.2.1 (ho i hi)
    exact ⟨by linarith,hl⟩
  have hu := transfer (s:=2) (r:=0) (W:=∅) (U:=2.8*scale x) (V:=74*scale x^5)
    p hk he le_rfl (by linarith : (x:ℝ) < 1.25*x) (by linarith) he'
    (by decide : 0 < 2) (by norm_num : (0:ℝ) < 0.1) (by norm_num : (0:ℝ) ≤ 0)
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
      have := p.large
      omega)
  change (1.25*(x:ℝ)-x)/(2:ℕ) ≤ (∑ i ∈ B, (cost 2 (a i)+0.1)) + _ + _ at hu
  norm_num only [Nat.cast_ofNat, card_empty, Nat.cast_zero, zero_mul,add_zero] at hu
  linarith only [hx,hu,hc,fee2 hx]

end
end Greedy373

namespace Greedy373
open OMA.S_oeis_a373789 Finset Prime373 Sieve373
noncomputable section

theorem row2 {x k : ℕ} (p : Prefix x k) (hk : 0 < k) (he : a k = x) (hthree : ¬ 3 ∣ x) :
    100*a (k+1) < 246*x := by
  by_contra! h
  have hx : 500000 ≤ (x:ℝ) := by exact_mod_cast p.large
  have he' : 2.46*(x:ℝ) ≤ a (k+1) := by
    have h' : 246*(x:ℝ) ≤ 100*a (k+1) := by exact_mod_cast h
    linarith
  let B := lefts x k (1.25*x) (2.46*x) 6 3
  have ho (i) (hi : i ∈ B) : ¬ 3 ∣ a i := by
    obtain ⟨hi,_,_,_,ht,_⟩ := lefts_spec p hi
    have hmod : a (i+1)%6 = 3 := (in_strip.mp ht).2.2
    exact not_prev_dvd (p:=3) (by decide) hi (by omega)
  have hc : ∑ i ∈ B, (cost 3 (a i)+0.03) ≤ 0.191*x := by
    rw [charge_eq]
    apply charge2 hx
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,_,hl,ht,hg⟩ := lefts_spec p hi
    have h1 := (in_strip.mp ht).1
    have h3 : (a i:ℝ) < x := Nat.cast_lt.mpr hl
    have h4 : 2 ∣ a i := by
      by_contra he
      have h2 : (4:ℝ)*a (i+1) < 5*a i := by exact_mod_cast hg.2.1 he
      linarith
    have h5 : (100:ℝ)*a (i+1) < 246*a i := by exact_mod_cast hg.2.2 h4 (ho i hi)
    exact ⟨by linarith,hl,h4,ho i hi⟩
  have hu := transfer (s:=3) (r:=3) (W:=∅) (U:=1.85*scale x) (V:=48*scale x^5)
    p hk he (by linarith : (x:ℝ) ≤ 1.25*x)
    (by linarith : 1.25*(x:ℝ) < 2.46*x) (by linarith) he'
    (by decide : 0 < 6) (by norm_num : (0:ℝ) < 0.03) (by norm_num : (0:ℝ) ≤ 0)
    (fun _ hn _ ↦ gp3 hn dvd_rfl) (fun _ hn hl ↦ extreme3 hx hn (Nat.cast_le.mpr hl))
    (fun i hi t ht d hd h2 htd ↦ by
      have hmod : t%6=3 := (in_strip.mp ht).2.2
      rw [show d=3 by have := hd.two_le; interval_cases d <;> omega]
      rcases mem_insert.mp hi with h|h
      · subst i; rwa [he]
      · exact ho i h)
    (fun i hi t ht hp ↦ by
      have hmod : t%6=3 := (in_strip.mp ht).2.2
      have h2 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (by omega)
      have := (in_strip.mp ht).1
      rw [← h2] at this
      norm_num at this
      linarith)
  change (2.46*(x:ℝ)-1.25*x)/(6:ℕ) ≤ (∑ i ∈ B, (cost 3 (a i)+0.03)) + _ + _ at hu
  norm_num only [Nat.cast_ofNat, card_empty, Nat.cast_zero, zero_mul,add_zero] at hu
  linarith only [hx,hu,hc,fee3 hx]

theorem row3 {x k : ℕ} (p : Prefix x k) (hk : 0 < k) (he : a k = x) :
    a (k+1) < 4*x := by
  by_contra! h
  have hx : 500000 ≤ (x:ℝ) := by exact_mod_cast p.large
  have he' : 4*(x:ℝ) ≤ a (k+1) := by exact_mod_cast h
  let B := lefts x k (2.46*x) (4*x) 2 1
  have hc : ∑ i ∈ B, (cost 2 (a i)+0.1) ≤ 0.116*x := by
    rw [charge_eq]
    apply charge3 hx
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,_,hl,ht,hg⟩ := lefts_spec p hi
    have h1 := (in_strip.mp ht).1
    have h3 : (a i:ℝ) < x := Nat.cast_lt.mpr hl
    have h4 : 2 ∣ a i := by
      by_contra he
      have h2 : (4:ℝ)*a (i+1) < 5*a i := by exact_mod_cast hg.2.1 he
      linarith
    have h5 : 3 ∣ a i := by
      by_contra he
      have h2 : (100:ℝ)*a (i+1) < 246*a i := by exact_mod_cast hg.2.2 h4 he
      linarith
    have h6 : (a (i+1):ℝ) < 4*a i := by exact_mod_cast hg.1
    exact ⟨by linarith,hl,by omega⟩
  have hu := transfer (s:=2) (r:=1) (W:=band (2.46*x) (4*x)) (U:=2.8*scale x) (V:=74*scale x^5)
    p hk he (by linarith : (x:ℝ) ≤ 2.46*x)
    (by linarith : 2.46*(x:ℝ) < 4*x) le_rfl he'
    (by decide : 0 < 2) (by norm_num : (0:ℝ) < 0.1) (by positivity : 0 ≤ 1.1*√(Real.log x))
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
  change (4*(x:ℝ)-2.46*x)/(2:ℕ) ≤ (∑ i ∈ B, (cost 2 (a i)+0.1)) + _ + _ at hu
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [hx,hu,hc,fee2 hx, few hx]

theorem all_good (hf : FiniteClaim) : AllGood := by
  have aux (x : ℕ) : ∀ k, 0 < k → a k = x → Cmp x → Good x (a (k+1)) := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
    intro k hk he hc
    rcases le_or_gt x 500000 with h|h
    · subst x
      exact hf.1 k hk h hc
    have p : Prefix x k := by
      refine ⟨h.le,hc,?_,?_⟩
      · intro i hi hik e
        exact hik.ne (injective (e.trans he.symm))
      · intro i hi hik hc hlt
        exact ih _ hlt i hi rfl hc
    exact ⟨row3 p hk he,row1 p hk he,fun _ ↦ row2 p hk he⟩
  exact fun n hn hc ↦ aux (a n) n hn rfl hc

theorem solved_of_finite (h : FiniteClaim) :
    ∀ m : ℕ, 1 ≤ m →
    ((∀ j : ℕ, 1 ≤ j → j < m → w j < w m) ↔
      (m = 1 ∨ m = 4 ∨ m = 6 ∨ m = 10 ∨ m.Prime)) :=
  finish (conclude h (all_good h))

end
end Greedy373

/-! ## Greedy choices and the two finite verification procedures -/

namespace Greedy373
open OMA.S_oeis_a373789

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

def testPrime (v : ℕ) := Nat.gcd (if v ≤ 1152 then Nat.factorial 256 else Nat.factorial 1152) v == 1

theorem test_prime {v : ℕ} (hl : 256 < v) (hu : v < 1327104) :
    testPrime v = true ↔ v.Prime := by
  unfold testPrime
  rw [beq_iff_eq]
  split
  · exact test_fact hl (by norm_num; omega) (by omega)
  · exact test_fact (by omega) (by norm_num; omega) (by omega)

theorem test_comp {v : ℕ} (hl : 256 < v) (hu : v < 1327104) :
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
open OMA.S_oeis_a373789

def tinyPrime (v : ℕ) : Bool :=
  if v ≤ 32 then decide v.Prime else Nat.gcd (Nat.factorial 32) v == 1

theorem tiny_correct {v : ℕ} (h : v ≤ 1024) : tinyPrime v = true ↔ v.Prime := by
  unfold tinyPrime
  split
  · simp
  · rw [beq_iff_eq]
    exact test_fact (by omega) h (by omega)

def validJump (x y : ℕ) : Bool :=
  if x%2 == 1 then decide (4*y < 5*x)
  else if x%3 == 0 then decide (y < 4*x) else decide (100*y < 246*x)

theorem validJump_sound {x y : ℕ} (h : validJump x y = true) : Good x y := by
  unfold validJump at h
  unfold Good
  split_ifs at h <;> simp only [decide_eq_true_eq,beq_iff_eq] at * <;> omega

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
open OMA.S_oeis_a373789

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
  let ok := s.ok && e < s.O && e < 2*s.E && 2*o < 3*s.E && 100*o < 246*e &&
    (s.pr || 4*e < 5*s.prev) && o < 1327104 && O < 1327104 && (!b || p < s.cap)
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
    (hb : 2*(s.O+2*k) < 3*s.E) (hu : s.O+2*k < 1327104) :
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
open OMA.S_oeis_a373789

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
open OMA.S_oeis_a373789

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

theorem good_short {x y : ℕ} (h : 4*y < 5*x) : Good x y := by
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
  have hpU : p < 1327104 := by omega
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
open OMA.S_oeis_a373789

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
    (hc : 500000 < s.cap) (he : 500000 < s.E) (ho : 500000 < s.O)
    (hl : 500000 < s.prev) : FiniteClaim := by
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

/-!
The initial verification starts after the seeds 1,2,3. Each little-endian
20-bit word encodes the next value and a bound up to which composites have
been certified to occur before some smaller prime. The finite checks verify
every choice, using bits for the used set and a product for active factors.
-/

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

/-!
From index 574 the states track the unused even numbers and unused odd
composites by two moving lower bounds with local bit sets. A transition
takes one even term, one odd composite and, when needed, a new prime.
The correctness argument above uses explicit checks on the transition
to recover the exact original greedy choices. Each checkpoint below
verifies 1024 transitions from its predecessor.
-/

namespace Greedy373

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem first_state : Reached start := start_ok slow574 rfl rfl (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r1 : Reached ⟨3545,2580,0,3549,0,2574,false,true⟩ :=
  progress first_state 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r2 : Reached ⟨6215,4626,2,6219,16,4620,false,true⟩ :=
  progress r1 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r3 : Reached ⟨8855,6672,6,8857,0,6664,false,true⟩ :=
  progress r2 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r4 : Reached ⟨11459,8724,0,11461,0,8716,false,true⟩ :=
  progress r3 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r5 : Reached ⟨14063,10770,2,14061,2,10758,false,true⟩ :=
  progress r4 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r6 : Reached ⟨16645,12820,0,16641,4,12796,false,true⟩ :=
  progress r5 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r7 : Reached ⟨7433,14868,0,19195,0,14868,true,true⟩ :=
  progress r6 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r8 : Reached ⟨21775,16914,2,21777,0,16896,false,true⟩ :=
  progress r7 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r9 : Reached ⟨24343,18964,0,24345,0,18960,false,true⟩ :=
  progress r8 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r10 : Reached ⟨26883,21012,0,26885,0,21004,false,true⟩ :=
  progress r9 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r11 : Reached ⟨29427,23058,2,29431,0,23056,false,true⟩ :=
  progress r10 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r12 : Reached ⟨12553,25108,0,31937,0,25108,true,true⟩ :=
  progress r11 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r13 : Reached ⟨34505,27150,14,34497,16,27144,false,true⟩ :=
  progress r12 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r14 : Reached ⟨37033,29204,0,37029,6,29188,false,true⟩ :=
  progress r13 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r15 : Reached ⟨39545,31248,6,39547,0,31236,false,true⟩ :=
  progress r14 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r16 : Reached ⟨42077,33300,0,42069,16,33294,false,true⟩ :=
  progress r15 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r17 : Reached ⟨44593,35348,0,44589,6,35340,false,true⟩ :=
  progress r16 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r18 : Reached ⟨47081,37392,6,47083,0,37380,false,true⟩ :=
  progress r17 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r19 : Reached ⟨49605,39444,0,49609,0,39436,false,true⟩ :=
  progress r18 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r20 : Reached ⟨52123,41490,2,52125,0,41488,false,true⟩ :=
  progress r19 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r21 : Reached ⟨54627,43540,0,54633,6,43530,false,true⟩ :=
  progress r20 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r22 : Reached ⟨57147,45588,0,57153,4,45570,false,true⟩ :=
  progress r21 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r23 : Reached ⟨59675,47634,2,59677,0,47628,false,true⟩ :=
  progress r22 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r24 : Reached ⟨62153,49684,0,62155,0,49680,false,true⟩ :=
  progress r23 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r25 : Reached ⟨64629,51732,0,64635,2,51700,false,true⟩ :=
  progress r24 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r26 : Reached ⟨67127,53780,0,67125,2,53764,false,true⟩ :=
  progress r25 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r27 : Reached ⟨69609,55828,0,69613,0,55800,false,true⟩ :=
  progress r26 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r28 : Reached ⟨72131,57876,0,72129,2,57858,false,true⟩ :=
  progress r27 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r29 : Reached ⟨74621,59924,0,74613,22,59920,false,true⟩ :=
  progress r28 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r30 : Reached ⟨77097,61970,2,77099,0,61968,false,true⟩ :=
  progress r29 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r31 : Reached ⟨32009,64020,0,79585,0,64020,true,true⟩ :=
  progress r30 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r32 : Reached ⟨82097,66066,2,82099,0,66060,false,true⟩ :=
  progress r31 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r33 : Reached ⟨84575,68116,0,84579,0,68110,false,true⟩ :=
  progress r32 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r34 : Reached ⟨35081,70164,0,87045,2,70164,true,true⟩ :=
  progress r33 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r35 : Reached ⟨89517,72210,2,89523,2,72192,false,true⟩ :=
  progress r34 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r36 : Reached ⟨92017,74260,0,92007,36,74244,false,true⟩ :=
  progress r35 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r37 : Reached ⟨38153,76308,0,94509,0,76308,true,true⟩ :=
  progress r36 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r38 : Reached ⟨97005,78354,2,97009,0,78328,false,true⟩ :=
  progress r37 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r39 : Reached ⟨99463,80400,6,99467,0,80388,false,true⟩ :=
  progress r38 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r40 : Reached ⟨101945,82452,0,101947,4,82440,false,true⟩ :=
  progress r39 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r41 : Reached ⟨104413,84500,0,104415,0,84474,false,true⟩ :=
  progress r40 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r42 : Reached ⟨106897,86548,0,106899,0,86544,false,true⟩ :=
  progress r41 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r43 : Reached ⟨109355,88596,0,109359,2,88588,false,true⟩ :=
  progress r42 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r44 : Reached ⟨111823,90642,2,111825,0,90640,false,true⟩ :=
  progress r43 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r45 : Reached ⟨114291,92690,2,114297,0,92676,false,true⟩ :=
  progress r44 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r46 : Reached ⟨116757,94740,0,116761,0,94728,false,true⟩ :=
  progress r45 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r47 : Reached ⟨119229,96786,2,119231,0,96768,false,true⟩ :=
  progress r46 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r48 : Reached ⟨121723,98836,0,121719,4,98826,false,true⟩ :=
  progress r47 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r49 : Reached ⟨124187,100884,0,124189,0,100878,false,true⟩ :=
  progress r48 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r50 : Reached ⟨126657,102930,2,126659,0,102924,false,true⟩ :=
  progress r49 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r51 : Reached ⟨129133,104980,0,129129,6,104970,false,true⟩ :=
  progress r50 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r52 : Reached ⟨131583,107028,0,131585,0,107010,false,true⟩ :=
  progress r51 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r53 : Reached ⟨134045,109074,2,134049,0,109038,false,true⟩ :=
  progress r52 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r54 : Reached ⟨136527,111122,2,136533,32,111090,false,true⟩ :=
  progress r53 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r55 : Reached ⟨138999,113172,0,138995,6,113140,false,true⟩ :=
  progress r54 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r56 : Reached ⟨141467,115218,2,141463,4,115204,false,true⟩ :=
  progress r55 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r57 : Reached ⟨143913,117268,0,143917,0,117260,false,true⟩ :=
  progress r56 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r58 : Reached ⟨146365,119316,0,146367,4,119304,false,true⟩ :=
  progress r57 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r59 : Reached ⟨148819,121364,0,148815,4,121360,false,true⟩ :=
  progress r58 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r60 : Reached ⟨151307,123412,0,151305,2,123408,false,true⟩ :=
  progress r59 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r61 : Reached ⟨153779,125460,0,153781,0,125442,false,true⟩ :=
  progress r60 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r62 : Reached ⟨156231,127506,2,156233,0,127482,false,true⟩ :=
  progress r61 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r63 : Reached ⟨158681,129552,6,158683,0,129522,false,true⟩ :=
  progress r62 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r64 : Reached ⟨161133,131604,0,161135,4,131580,false,true⟩ :=
  progress r63 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r65 : Reached ⟨163583,133650,2,163585,0,133644,false,true⟩ :=
  progress r64 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r66 : Reached ⟨166017,135700,0,166023,2,135688,false,true⟩ :=
  progress r65 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r67 : Reached ⟨168459,137748,0,168465,2,137724,false,true⟩ :=
  progress r66 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r68 : Reached ⟨170931,139796,0,170925,28,139746,false,true⟩ :=
  progress r67 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r69 : Reached ⟨70921,141844,0,173385,0,141844,true,true⟩ :=
  progress r68 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r70 : Reached ⟨175809,143892,0,175813,0,143880,false,true⟩ :=
  progress r69 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r71 : Reached ⟨178275,145938,2,178279,0,145920,false,true⟩ :=
  progress r70 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r72 : Reached ⟨180759,147988,0,180765,0,147942,false,true⟩ :=
  progress r71 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r73 : Reached ⟨75017,150036,0,183201,0,150036,true,true⟩ :=
  progress r72 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r74 : Reached ⟨185663,152084,0,185655,22,152080,false,true⟩ :=
  progress r73 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r75 : Reached ⟨188125,154130,2,188119,8,154096,false,true⟩ :=
  progress r74 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r76 : Reached ⟨190563,156180,0,190567,0,156160,false,true⟩ :=
  progress r75 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r77 : Reached ⟨193041,158226,2,193039,2,158224,false,true⟩ :=
  progress r76 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r78 : Reached ⟨195481,160272,6,195483,0,160218,false,true⟩ :=
  progress r77 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r79 : Reached ⟨197919,162324,0,197925,0,162312,false,true⟩ :=
  progress r78 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r80 : Reached ⟨200377,164370,2,200379,0,164358,false,true⟩ :=
  progress r79 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r81 : Reached ⟨202809,166418,2,202813,0,166410,false,true⟩ :=
  progress r80 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r82 : Reached ⟨205245,168468,0,205247,2,168456,false,true⟩ :=
  progress r81 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r83 : Reached ⟨207713,170514,2,207715,0,170490,false,true⟩ :=
  progress r82 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r84 : Reached ⟨210183,172562,2,210185,64,172540,false,true⟩ :=
  progress r83 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r85 : Reached ⟨212621,174612,0,212623,0,174600,false,true⟩ :=
  progress r84 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r86 : Reached ⟨215065,176660,0,215061,4,176656,false,true⟩ :=
  progress r85 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r87 : Reached ⟨217491,178708,0,217497,0,178650,false,true⟩ :=
  progress r86 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r88 : Reached ⟨219951,180756,0,219955,8,180744,false,true⟩ :=
  progress r87 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r89 : Reached ⟨222401,182804,0,222405,0,182796,false,true⟩ :=
  progress r88 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r90 : Reached ⟨224839,184852,0,224835,6,184830,false,true⟩ :=
  progress r89 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r91 : Reached ⟨227279,186900,0,227283,0,186850,false,true⟩ :=
  progress r90 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r92 : Reached ⟨229743,188948,0,229749,0,188928,false,true⟩ :=
  progress r91 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r93 : Reached ⟨232205,190996,0,232201,4,190968,false,true⟩ :=
  progress r92 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r94 : Reached ⟨234615,193044,0,234617,0,193032,false,true⟩ :=
  progress r93 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r95 : Reached ⟨237037,195092,0,237033,4,195048,false,true⟩ :=
  progress r94 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r96 : Reached ⟨239463,197140,0,239469,2,197128,false,true⟩ :=
  progress r95 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r97 : Reached ⟨241929,199188,0,241933,0,199160,false,true⟩ :=
  progress r96 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r98 : Reached ⟨244361,201234,2,244363,0,201228,false,true⟩ :=
  progress r97 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r99 : Reached ⟨246821,203284,0,246823,0,203280,false,true⟩ :=
  progress r98 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r100 : Reached ⟨102667,205326,22,249277,0,205326,true,true⟩ :=
  progress r99 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r101 : Reached ⟨251717,207380,0,251715,2,207372,false,true⟩ :=
  progress r100 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r102 : Reached ⟨254145,209426,2,254151,0,209418,false,true⟩ :=
  progress r101 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r103 : Reached ⟨256591,211470,22,256593,0,211468,false,true⟩ :=
  progress r102 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r104 : Reached ⟨259025,213522,2,259027,0,213520,false,true⟩ :=
  progress r103 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r105 : Reached ⟨261443,215572,0,261435,18,215550,false,true⟩ :=
  progress r104 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r106 : Reached ⟨263865,217620,0,263871,2,217602,false,true⟩ :=
  progress r105 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r107 : Reached ⟨266317,219668,0,266319,0,219664,false,true⟩ :=
  progress r106 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r108 : Reached ⟨268765,221712,6,268767,0,221700,false,true⟩ :=
  progress r107 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r109 : Reached ⟨271225,223762,4,271227,0,223744,false,true⟩ :=
  progress r108 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r110 : Reached ⟨273659,225812,0,273651,16,225804,false,true⟩ :=
  progress r109 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r111 : Reached ⟨276095,227860,0,276099,0,227838,false,true⟩ :=
  progress r110 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r112 : Reached ⟨278519,229908,0,278517,2,229878,false,true⟩ :=
  progress r111 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r113 : Reached ⟨280959,231954,2,280961,0,231918,false,true⟩ :=
  progress r112 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r114 : Reached ⟨283391,234000,6,283393,0,233982,false,true⟩ :=
  progress r113 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r115 : Reached ⟨285845,236052,0,285849,2,235984,false,true⟩ :=
  progress r114 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r116 : Reached ⟨288229,238098,4,288231,0,238092,false,true⟩ :=
  progress r115 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r117 : Reached ⟨290693,240148,0,290691,2,240136,false,true⟩ :=
  progress r116 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r118 : Reached ⟨293109,242190,22,293111,0,242160,false,true⟩ :=
  progress r117 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r119 : Reached ⟨295525,244244,0,295527,0,244236,false,true⟩ :=
  progress r118 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r120 : Reached ⟨297949,246292,0,297945,6,246288,false,true⟩ :=
  progress r119 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r121 : Reached ⟨300363,248340,0,300369,0,248304,false,true⟩ :=
  progress r120 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r122 : Reached ⟨302797,250386,2,302793,4,250368,false,true⟩ :=
  progress r121 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r123 : Reached ⟨305265,252436,0,305271,0,252424,false,true⟩ :=
  progress r122 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r124 : Reached ⟨307717,254484,0,307719,0,254478,false,true⟩ :=
  progress r123 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r125 : Reached ⟨310133,256532,0,310125,16,256506,false,true⟩ :=
  progress r124 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r126 : Reached ⟨129289,258580,0,312545,0,258580,true,true⟩ :=
  progress r125 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r127 : Reached ⟨314991,260628,0,314995,0,260616,false,true⟩ :=
  progress r126 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r128 : Reached ⟨317429,262676,0,317433,2,262638,false,true⟩ :=
  progress r127 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r129 : Reached ⟨319903,264724,0,319893,32,264720,false,true⟩ :=
  progress r128 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r130 : Reached ⟨133387,266770,4,322337,0,266770,true,true⟩ :=
  progress r129 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r131 : Reached ⟨324759,268818,2,324761,0,268800,false,true⟩ :=
  progress r130 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r132 : Reached ⟨135433,270868,0,327195,2,270868,true,true⟩ :=
  progress r131 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r133 : Reached ⟨329641,272916,0,329637,4,272908,false,true⟩ :=
  progress r132 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r134 : Reached ⟨332079,274962,2,332083,0,274956,false,true⟩ :=
  progress r133 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r135 : Reached ⟨334495,277008,6,334499,0,276996,false,true⟩ :=
  progress r134 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r136 : Reached ⟨336937,279060,0,336939,0,279018,false,true⟩ :=
  progress r135 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r137 : Reached ⟨339361,281106,4,339363,0,281104,false,true⟩ :=
  progress r136 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r138 : Reached ⟨341789,283156,0,341775,156,283104,false,true⟩ :=
  progress r137 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r139 : Reached ⟨142601,285204,0,344211,0,285204,true,true⟩ :=
  progress r138 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r140 : Reached ⟨346655,287250,4,346653,2,287232,false,true⟩ :=
  progress r139 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r141 : Reached ⟨349069,289300,0,349071,2,289260,false,true⟩ :=
  progress r140 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r142 : Reached ⟨351513,291348,0,351515,0,291320,false,true⟩ :=
  progress r141 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r143 : Reached ⟨353951,293394,2,353947,4,293368,false,true⟩ :=
  progress r142 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r144 : Reached ⟨356377,295440,6,356379,0,295416,false,true⟩ :=
  progress r143 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r145 : Reached ⟨358797,297492,0,358801,0,297456,false,true⟩ :=
  progress r144 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r146 : Reached ⟨361181,299538,2,361185,0,299532,false,true⟩ :=
  progress r145 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r147 : Reached ⟨363631,301588,0,363633,0,301578,false,true⟩ :=
  progress r146 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r148 : Reached ⟨151817,303636,0,366057,2,303636,true,true⟩ :=
  progress r147 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r149 : Reached ⟨368497,305682,2,368499,0,305680,false,true⟩ :=
  progress r148 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r150 : Reached ⟨370885,307732,0,370875,34,307684,false,true⟩ :=
  progress r149 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r151 : Reached ⟨373293,309780,0,373303,0,309768,false,true⟩ :=
  progress r150 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r152 : Reached ⟨375745,311828,0,375741,4,311788,false,true⟩ :=
  progress r151 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r153 : Reached ⟨378153,313876,0,378147,24,313824,false,true⟩ :=
  progress r152 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r154 : Reached ⟨380581,315924,0,380583,0,315898,false,true⟩ :=
  progress r153 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r155 : Reached ⟨382987,317970,2,382989,0,317964,false,true⟩ :=
  progress r154 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r156 : Reached ⟨160009,320020,0,385429,0,320020,true,true⟩ :=
  progress r155 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r157 : Reached ⟨387835,322068,0,387837,0,322062,false,true⟩ :=
  progress r156 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r158 : Reached ⟨390265,324114,2,390267,0,324108,false,true⟩ :=
  progress r157 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r159 : Reached ⟨392709,326164,0,392713,0,326128,false,true⟩ :=
  progress r158 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r160 : Reached ⟨395167,328212,0,395163,6,328188,false,true⟩ :=
  progress r159 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r161 : Reached ⟨397571,330260,0,397563,18,330204,false,true⟩ :=
  progress r160 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r162 : Reached ⟨399999,332308,0,400001,2,332298,false,true⟩ :=
  progress r161 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r163 : Reached ⟨402397,334356,0,402399,0,334350,false,true⟩ :=
  progress r162 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r164 : Reached ⟨404795,336402,2,404797,0,336392,false,true⟩ :=
  progress r163 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r165 : Reached ⟨407187,338452,0,407193,0,338440,false,true⟩ :=
  progress r164 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r166 : Reached ⟨170249,340500,0,409635,0,340500,true,true⟩ :=
  progress r165 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r167 : Reached ⟨412075,342546,2,412077,2,342540,false,true⟩ :=
  progress r166 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r168 : Reached ⟨414475,344596,0,414477,2,344586,false,true⟩ :=
  progress r167 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r169 : Reached ⟨416905,346644,0,416907,0,346614,false,true⟩ :=
  progress r168 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r170 : Reached ⟨419347,348692,0,419337,38,348672,false,true⟩ :=
  progress r169 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r171 : Reached ⟨421765,350740,0,421767,0,350718,false,true⟩ :=
  progress r170 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r172 : Reached ⟨424193,352788,0,424197,0,352776,false,true⟩ :=
  progress r171 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r173 : Reached ⟨426589,354834,2,426591,0,354820,false,true⟩ :=
  progress r172 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r174 : Reached ⟨178441,356884,0,429005,0,356884,true,true⟩ :=
  progress r173 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r175 : Reached ⟨431459,358932,0,431457,2,358920,false,true⟩ :=
  progress r174 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r176 : Reached ⟨433907,360980,0,433905,2,360942,false,true⟩ :=
  progress r175 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r177 : Reached ⟨181513,363028,0,436347,2,363028,true,true⟩ :=
  progress r176 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r178 : Reached ⟨438739,365076,0,438741,0,365070,false,true⟩ :=
  progress r177 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r179 : Reached ⟨441165,367122,2,441167,0,367050,false,true⟩ :=
  progress r178 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r180 : Reached ⟨443617,369170,4,443607,52,369150,false,true⟩ :=
  progress r179 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r181 : Reached ⟨446029,371220,0,446025,6,371200,false,true⟩ :=
  progress r180 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r182 : Reached ⟨448423,373268,0,448419,4,373256,false,true⟩ :=
  progress r181 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r183 : Reached ⟨450855,375316,0,450861,0,375300,false,true⟩ :=
  progress r182 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r184 : Reached ⟨453251,377364,0,453249,2,377358,false,true⟩ :=
  progress r183 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r185 : Reached ⟨455663,379410,2,455665,0,379398,false,true⟩ :=
  progress r184 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r186 : Reached ⟨458079,381460,0,458073,30,381432,false,true⟩ :=
  progress r185 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r187 : Reached ⟨460467,383508,0,460471,0,383500,false,true⟩ :=
  progress r186 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r188 : Reached ⟨462861,385554,2,462867,0,385530,false,true⟩ :=
  progress r187 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r189 : Reached ⟨465315,387604,0,465321,0,387600,false,true⟩ :=
  progress r188 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r190 : Reached ⟨467711,389652,0,467715,0,389640,false,true⟩ :=
  progress r189 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r191 : Reached ⟨470137,391700,0,470139,0,391636,false,true⟩ :=
  progress r190 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r192 : Reached ⟨196873,393748,0,472587,0,393748,true,true⟩ :=
  progress r191 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r193 : Reached ⟨475007,395796,0,475009,0,395788,false,true⟩ :=
  progress r192 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r194 : Reached ⟨477431,397844,0,477429,2,397804,false,true⟩ :=
  progress r193 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r195 : Reached ⟨479853,399892,0,479855,0,399868,false,true⟩ :=
  progress r194 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r196 : Reached ⟨482275,401940,0,482277,0,401860,false,true⟩ :=
  progress r195 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r197 : Reached ⟨484695,403986,2,484697,0,403956,false,true⟩ :=
  progress r196 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r198 : Reached ⟨487081,406036,0,487077,4,406032,false,true⟩ :=
  progress r197 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r199 : Reached ⟨489511,408084,0,489513,0,408042,false,true⟩ :=
  progress r198 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r200 : Reached ⟨491941,410132,0,491937,4,410124,false,true⟩ :=
  progress r199 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r201 : Reached ⟨494337,412180,0,494343,2,412168,false,true⟩ :=
  progress r200 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r202 : Reached ⟨207113,414228,0,496775,2,414228,true,true⟩ :=
  progress r201 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r203 : Reached ⟨499201,416276,0,499203,0,416260,false,true⟩ :=
  progress r202 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r204 : Reached ⟨501627,418324,0,501631,0,418320,false,true⟩ :=
  progress r203 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r205 : Reached ⟨504021,420372,0,504015,12,420348,false,true⟩ :=
  progress r204 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r206 : Reached ⟨506437,422418,2,506439,0,422400,false,true⟩ :=
  progress r205 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r207 : Reached ⟨508839,424468,0,508845,0,424456,false,true⟩ :=
  progress r206 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r208 : Reached ⟨511265,426510,22,511267,0,426504,false,true⟩ :=
  progress r207 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r209 : Reached ⟨513667,428562,2,513671,0,428520,false,true⟩ :=
  progress r208 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r210 : Reached ⟨516073,430612,0,516069,6,430596,false,true⟩ :=
  progress r209 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r211 : Reached ⟨216329,432660,0,518531,0,432660,true,true⟩ :=
  progress r210 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r212 : Reached ⟨520939,434708,0,520935,6,434700,false,true⟩ :=
  progress r211 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r213 : Reached ⟨523359,436752,6,523363,0,436738,false,true⟩ :=
  progress r212 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r214 : Reached ⟨525783,438802,2,525789,0,438780,false,true⟩ :=
  progress r213 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r215 : Reached ⟨528209,440850,2,528211,0,440844,false,true⟩ :=
  progress r214 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r216 : Reached ⟨530619,442900,0,530625,0,442890,false,true⟩ :=
  progress r215 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r217 : Reached ⟨533031,444948,0,533035,0,444924,false,true⟩ :=
  progress r216 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r218 : Reached ⟨535423,446996,0,535425,0,446988,false,true⟩ :=
  progress r217 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r219 : Reached ⟨537843,449044,0,537845,8,449028,false,true⟩ :=
  progress r218 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r220 : Reached ⟨540243,451092,0,540245,0,451060,false,true⟩ :=
  progress r219 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r221 : Reached ⟨542659,453140,0,542661,0,453108,false,true⟩ :=
  progress r220 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r222 : Reached ⟨545069,455184,6,545071,0,455178,false,true⟩ :=
  progress r221 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r223 : Reached ⟨547457,457236,0,547459,0,457230,false,true⟩ :=
  progress r222 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r224 : Reached ⟨549893,459284,0,549885,22,459280,false,true⟩ :=
  progress r223 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r225 : Reached ⟨552307,461330,4,552303,6,461328,false,true⟩ :=
  progress r224 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r226 : Reached ⟨554705,463380,0,554709,0,463350,false,true⟩ :=
  progress r225 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r227 : Reached ⟨557129,465428,0,557127,2,465424,false,true⟩ :=
  progress r226 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r228 : Reached ⟨559507,467474,2,559509,0,467428,false,true⟩ :=
  progress r227 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r229 : Reached ⟨561915,469524,0,561921,0,469500,false,true⟩ :=
  progress r228 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r230 : Reached ⟨564341,471572,0,564339,2,471568,false,true⟩ :=
  progress r229 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r231 : Reached ⟨566751,473620,0,566753,2,473616,false,true⟩ :=
  progress r230 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r232 : Reached ⟨569145,475668,0,569149,0,475644,false,true⟩ :=
  progress r231 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r233 : Reached ⟨571571,477714,2,571573,0,477708,false,true⟩ :=
  progress r232 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r234 : Reached ⟨574005,479764,0,574007,0,479760,false,true⟩ :=
  progress r233 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r235 : Reached ⟨576407,481812,0,576405,6,481794,false,true⟩ :=
  progress r234 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r236 : Reached ⟨578833,483858,2,578835,0,483844,false,true⟩ :=
  progress r235 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r237 : Reached ⟨581235,485908,0,581241,18,485856,false,true⟩ :=
  progress r236 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r238 : Reached ⟨583663,487956,0,583665,0,487944,false,true⟩ :=
  progress r237 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r239 : Reached ⟨586075,490002,2,586079,0,489996,false,true⟩ :=
  progress r238 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r240 : Reached ⟨588533,492052,0,588525,18,492036,false,true⟩ :=
  progress r239 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r241 : Reached ⟨590901,494100,0,590905,0,494064,false,true⟩ :=
  progress r240 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r242 : Reached ⟨593315,496146,2,593317,0,496144,false,true⟩ :=
  progress r241 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r243 : Reached ⟨595735,498192,6,595739,0,498190,false,true⟩ :=
  progress r242 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r244 : Reached ⟨598145,500244,0,598143,2,500220,false,true⟩ :=
  progress r243 10 _ (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 30000000 in
theorem r245 : Reached ⟨600545,502290,2,600547,0,502284,false,true⟩ :=
  progress r244 10 _ (by decide +kernel)

theorem finite_check : FiniteClaim := finite_of_end r245 (by decide) (by decide) (by decide) (by decide)

end Greedy373

theorem OMA.solution : type_of% @OMA.S_oeis_a373789.main := by
  exact Greedy373.solved_of_finite Greedy373.finite_check
