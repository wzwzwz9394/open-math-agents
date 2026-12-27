import OMAStatements.S_oeis_a088910

/-!
# OEIS A088910

Source: https://oeis.org/A088910
Credit: @bufoproover

Shorter proof by @micmor624. Keep @bufoproover's witness 149416.
Remove the exceptional primes 2, 3 and 5. Among the remaining primes,
count the positive and negative squares separately. Each is 1 or 49
modulo 120, so we need only four counts to determine the residue.
The remaining cases reduce to two targets for a sum of two squares,
one for three squares, and one for a difference with bounded gap.
We also exhibit six terms, proving the exact minimum at this witness.
-/

namespace PrimeSquareCheck
open Finset

def sq (s : Finset ℕ) : ℕ := ∑ i ∈ s, i^2

def good (s : Finset ℕ) := ∀ i ∈ s, 5 < i ∧ Nat.Prime i

set_option maxRecDepth 8000 in
theorem residue {s : Finset ℕ} (h : good s) :
    ∃ j ≤ s.card, sq s % 120 = (s.card + 48 * j) % 120 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp [sq]⟩
  | @insert p s hp ih =>
    obtain ⟨j, hj, he⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨hlt, hpr⟩ := h p (mem_insert_self ..)
    have cop : p.Coprime 120 := hpr.coprime_iff_not_dvd.mpr (by
      rw [show 120 = 2^3 * 3 * 5 by decide]
      intro hd
      rcases hpr.dvd_mul.mp hd with hm | h5
      · rcases hpr.dvd_mul.mp hm with h2 | h3
        · exact (hpr.dvd_of_dvd_pow h2 |> Nat.le_of_dvd (by decide : 0 < 2)) |>.not_gt (by omega)
        · have := Nat.le_of_dvd (by decide : 0 < 3) h3
          omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) h5
        omega)
    have table : ∀ i : Fin 120, i.val.Coprime 120 →
        i.val^2 % 120 = 1 ∨ i.val^2 % 120 = 49 := by decide +kernel
    have ht := table ⟨p%120, by omega⟩ (by change Nat.gcd (p % 120) 120 = 1; rw [← Nat.gcd_rec,Nat.gcd_comm]; exact cop)
    change (p%120)^2%120 = 1 ∨ (p%120)^2%120 = 49 at ht
    rw [← Nat.pow_mod] at ht
    rw [card_insert_of_notMem hp, show sq (insert p s) = p^2 + sq s by simp [sq, hp]]
    rcases ht with h1 | h1
    · exact ⟨j, by omega, by omega⟩
    · exact ⟨j+1, by omega, by omega⟩

def signs : List ℤ := [-1,0,1]

theorem peel (s : Finset ℕ) (e : ℕ → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (t : ℕ) :
    ∃ c ∈ signs, (s.erase t).card + c.natAbs = s.card ∧
      ∑ i ∈ s, e i * (i:ℤ)^2 =
        c * (t:ℤ)^2 + ∑ i ∈ s.erase t, e i * (i:ℤ)^2 := by
  by_cases ht : t ∈ s
  · refine ⟨e t, ?_, ?_, (add_sum_erase s _ ht).symm⟩
    · rcases he t with h|h <;> simp [signs,h]
    · rcases he t with h|h <;> simpa [h] using card_erase_add_one ht
  · exact ⟨0, by decide, by simp [ht], by simp [ht]⟩

set_option maxRecDepth 12000 in
theorem patterns :
    ∀ a ∈ signs, ∀ b ∈ signs, ∀ c ∈ signs,
    ∀ x ∈ List.range 6, ∀ y ∈ List.range 6, 0 < x →
    x + y + a.natAbs + b.natAbs + c.natAbs ≤ 5 →
    ∀ j ∈ List.range (x+1), ∀ l ∈ List.range (y+1),
    let d := 149416 - 4*a - 9*b - 25*c
    d % 120 = ((x:ℤ) + 48*j - y - 48*l) % 120 →
    (x = 1 ∧ y = 1 ∧ d = 149400) ∨
    (x = 2 ∧ y = 0 ∧ (d = 149450 ∨ d = 149378)) ∨
    (x = 3 ∧ y = 0 ∧ d = 149403) := by decide +kernel

-- Trial factors for both the small primes table and the gap test.
def composite (n : ℕ) := [2,3,5,7,11,13,17,19,41].any (fun i => 1 < i && i < n && n % i == 0)

theorem reject {n : ℕ} (h : composite n) (hp : n.Prime) : False := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2)
  omega

set_option maxRecDepth 12000 in
theorem diff (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (e : p^2 = 149400 + q^2) : False := by
  have lt : q < p := by nlinarith
  -- d = p - q divides 149400, and p + q is then determined.
  have prod : (p-q)*(p+q) = 149400 := by
    have he : p = p - q + q := by omega
    nlinarith [congrArg (fun n : ℕ => n * (p+q)) he]
  have bound : p-q < 387 := by nlinarith [Nat.sub_add_cancel lt.le]
  have check : ∀ d ∈ List.range 387, 0 < d → 149400 % d = 0 →
      (149400/d+d)%2 = 0 →
      composite ((149400/d+d)/2) = true ∨ composite ((149400/d-d)/2) = true := by
    decide +kernel
  have eq := Nat.div_eq_of_eq_mul_right (show 0 < p-q by omega) prod.symm
  have h := check (p-q) (List.mem_range.mpr bound) (by omega)
    (Nat.mod_eq_zero_of_dvd ⟨_,prod.symm⟩) (by rw [eq]; omega)
  rw [eq,show (p+q+(p-q))/2 = p by omega, show (p+q-(p-q))/2 = q by omega] at h
  exact h.elim (fun u => reject u hp) (fun u => reject u hq)

-- This list only needs to contain all the possible primes in the range.
def ps : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383]

set_option maxRecDepth 12000 in
theorem small {p : ℕ} (hp : 5 < p ∧ Nat.Prime p) (h : p^2 ≤ 149450) : p ∈ ps := by
  have test : ∀ i ∈ List.range 387, 5 < i → composite i = true ∨ i ∈ ps := by decide +kernel
  have b : p < 387 := by nlinarith
  exact (test p (List.mem_range.mpr b) hp.1).resolve_left (fun hh => reject hh hp.2)

set_option maxRecDepth 12000 in
theorem pos {s : Finset ℕ} (h : good s)
    (bad : (s.card = 2 ∧ (sq s = 149450 ∨ sq s = 149378)) ∨
      (s.card = 3 ∧ sq s = 149403)) : False := by
  have mem (p) (hp : p ∈ s) : p ∈ ps := by
    have : p^2 ≤ sq s := single_le_sum (f := fun i : ℕ => i^2) (by simp) hp
    exact small (h p hp) (by omega)
  rcases bad with ⟨h2,hs⟩ | ⟨h3,hs⟩
  · obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp h2
    have table : ∀ p ∈ ps, ∀ q ∈ ps, ¬ (p^2+q^2 = 149450 ∨ p^2+q^2 = 149378) := by
      decide +kernel
    apply table p (mem p (by simp)) q (mem q (by simp))
    simpa [sq,hpq] using hs
  · obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := card_eq_three.mp h3
    simp [sq,hpq,hpr,hqr,← add_assoc] at hs
    -- Three residues 1 or 4 summing to 3 modulo 5 must all be 1.
    have md : ∀ i ∈ ps, i^2 % 5 = 1 ∨ i^2 % 5 = 4 := by decide +kernel
    have m := md p (mem p (by simp))
    have n := md q (mem q (by simp))
    have t := md r (mem r (by simp))
    let L := ps.filter (fun i => i^2 % 5 == 1)
    have table : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
        x ≠ y → x ≠ z → y ≠ z → x^2+y^2+z^2 ≠ 149403 := by
      unfold L
      decide +kernel
    apply table p _ q _ r _ hpq hpr hqr hs
    all_goals apply List.mem_filter.mpr; exact ⟨mem _ (by simp), by rw [beq_iff_eq]; omega⟩

theorem eliminate (P Q : Finset ℕ) (hP : good P) (hQ : good Q)
    (a b c : ℤ) (ha : a ∈ signs) (hb : b ∈ signs) (hc : c ∈ signs)
    (size : P.card + Q.card + a.natAbs + b.natAbs + c.natAbs ≤ 5)
    (eq : 149416 - 4*a - 9*b - 25*c = (sq P:ℤ) - sq Q) : False := by
  have hp : 0 < P.card := by
    by_contra! h
    have hz : sq P = 0 := by simp [sq,card_eq_zero.mp (by omega : P.card = 0)]
    simp [signs] at ha hb hc
    omega
  obtain ⟨j, hj, he⟩ := residue hP
  obtain ⟨l, hl, hf⟩ := residue hQ
  have h := patterns a ha b hb c hc P.card (List.mem_range.mpr (by omega))
    Q.card (List.mem_range.mpr (by omega)) hp size j (List.mem_range.mpr (by omega))
      l (List.mem_range.mpr (by omega)) (by omega)
  rcases h with ⟨h1,h2,h3⟩ | h | h
  · obtain ⟨p,rfl⟩ := card_eq_one.mp h1
    obtain ⟨q,rfl⟩ := card_eq_one.mp h2
    rw [h3] at eq
    simp only [sq, sum_singleton] at eq
    exact diff p q (hP p (by simp)).2 (hQ q (by simp)).2 (by omega)
  all_goals
    have hz : sq Q = 0 := by simp [sq,card_eq_zero.mp h.2.1]
    exact pos hP (by omega)

theorem noSum (s : Finset ℕ) (e : ℕ → ℤ) (hs : s.card ≤ 5)
    (hp : ∀ p ∈ s, Nat.Prime p) (he : ∀ i, e i = 1 ∨ e i = -1)
    (eq : ∑ p ∈ s, e p * (p:ℤ)^2 = 149416) : False := by
  obtain ⟨a,ha,h1,f1⟩ := peel s e he 2
  obtain ⟨b,hb,h2,f2⟩ := peel (s.erase 2) e he 3
  obtain ⟨c,hc,h3,f3⟩ := peel ((s.erase 2).erase 3) e he 5
  let T := ((s.erase 2).erase 3).erase 5
  have gt (p) (h : p ∈ T) : 5 < p ∧ Nat.Prime p := by
    simp [T] at h
    have u := hp p h.2.2.2
    exact ⟨by
      have := u.two_le
      have := u.eq_two_or_odd
      omega, u⟩
  let P := T.filter (fun p => e p = 1)
  let Q := T.filter (fun p => ¬e p = 1)
  apply eliminate P Q (fun i hi => gt _ (mem_filter.mp hi).1)
    (fun i hi => gt _ (mem_filter.mp hi).1) a b c ha hb hc
  · have count : P.card + Q.card = T.card := card_filter_add_card_filter_not ..
    change T.card + _ = _ at h3
    omega
  · rw [f1,f2,f3] at eq
    have hp' : ∑ p ∈ P, e p * (p:ℤ)^2 = (sq P:ℤ) := by
      unfold sq
      push_cast
      exact sum_congr rfl fun p h => by simp [(mem_filter.mp h).2]
    have hq' : ∑ p ∈ Q, e p * (p:ℤ)^2 = -(sq Q:ℤ) := by
      unfold sq
      push_cast
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun p h => by simp [(he p).resolve_left (mem_filter.mp h).2]
    have split := sum_filter_add_sum_filter_not T (fun p => e p = 1) (fun p => e p * (p:ℤ)^2)
    rw [hp',hq'] at split
    rw [← split] at eq
    norm_num at eq
    linarith

open OMA.S_oeis_a088910

theorem least : IsLeast {k : ℕ | 1 ≤ k ∧ Rep 149416 k} 6 := by
  constructor
  · refine ⟨by decide, [193,197,271,3,5,7].get, ?_, ?_, (fun i => if i.val < 3 then 1 else -1), ?_, ?_⟩
    · unfold Function.Injective
      decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  intro k h
  by_contra! hlt
  have le : k ≤ 5 := by omega
  obtain ⟨hk,p,inj,prime,e,sign,eq⟩ := h
  let _ : NeZero k := ⟨by omega⟩
  apply PrimeSquareCheck.noSum (Finset.univ.image p) (e ∘ Function.invFun p)
  · simpa [Finset.card_image_of_injective _ inj] using le
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact prime i
  · exact fun _ => sign _
  · rw [Finset.sum_image inj.injOn]
    simpa only [Function.comp_apply,Function.leftInverse_invFun inj _,Nat.cast_ofNat] using eq

end PrimeSquareCheck

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088910.main) := by
  intro h
  obtain ⟨k,hk,le,rep⟩ := h 149416
  exact (by decide : ¬ (6 ≤ 5)) ((@PrimeSquareCheck.least.2 k ⟨hk,rep⟩).trans le)

