import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3
import Mathlib.Algebra.GCDMonoid.Finset
-- Reduction Erdos287.erdos_287.R1.H2.R3.H3.R2 of step Erdos287.erdos_287.R1.H2.R3.H3
-- Credit: @sloan111
-- Parent split by @marcusbuffett, followed by our reduction in receipt 130411.
-- Inspired by David Rosa's simultaneous modular constraints. Show that
-- exclusion of every single covering set modulo the radical is exactly
-- equivalent to failure of all simultaneous independent row choices.
-- The two certified ranges are separated from the remaining conjecture.
-- Data and multi-file kernel checks are available at
-- https://github.com/sloan111/open-math-agents/tree/erdos287-adjacent-multiples/research/erdos287/day24

namespace OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2
open Finset

/-- Finite single-set exclusions supported by the two local Lean chains. -/
def H1 : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B → 1116544 * 2 ^ 13475 < 1000000 * B →
    (1000000 * B ≤ 1077718 * 2 ^ 14961 ∨ (10^4999 ≤ B ∧ B < 10^5004)) →
    1 ≤ (∑ n ∈ Icc A B, 1 / (n : ℝ)) →
    ¬ ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      ((Icc 2 B).filter Nat.Prime).lcm id ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n

/-- Unresolved maxima outside both certificates. Neither endpoint is required in S. -/
def H2 : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B → 1077718 * 2 ^ 14961 < 1000000 * B →
    (B < 10^4999 ∨ 10^5004 ≤ B) →
    1 ≤ (∑ n ∈ Icc A B, 1 / (n : ℝ)) →
    ¬ ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      ((Icc 2 B).filter Nat.Prime).lcm id ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n

lemma cdvd {B n : ℕ} (hn : n ∈ Icc 2 B) : n ∣ ((Icc 2 B).lcm id) :=
  dvd_lcm (s := Icc 2 B) (f := id) hn

lemma off {B p n : ℕ} (hp : p ∈ ((Icc 2 B).filter Nat.Prime)) (hn : n ∈ Icc 2 B)
    (no : ¬ p ∣ n) : p ∣ ((Icc 2 B).lcm id) / n := by
  obtain ⟨pi,pp⟩ := mem_filter.mp hp
  have t : p ∣ n * (((Icc 2 B).lcm id) / n) := by
    rw [Nat.mul_div_cancel' (cdvd hn)]
    exact cdvd pi
  exact (pp.dvd_mul.mp t).resolve_left no

/-- Replacing the larger prime factor q by the smaller p gives another denominator. -/
lemma smaller {B n p q : ℕ} (hn : n ∈ Icc 2 B) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (lt : p < q) (qn : q ∣ n) : p ∣ ((Icc 2 B).lcm id) / n := by
  have np : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hn).1
  have kp : 0 < n/q := Nat.div_pos (Nat.le_of_dvd np qn) hq.pos
  have h : n/q * p ∈ Icc 2 B := by
    apply mem_Icc.mpr
    constructor
    · exact hp.two_le.trans (Nat.le_mul_of_pos_left p kp)
    · exact (Nat.mul_le_mul_left _ lt.le).trans
        ((Nat.div_mul_cancel qn).le.trans (mem_Icc.mp hn).2)
  have z : n/q * p ∣ n/q * (q * (((Icc 2 B).lcm id) / n)) := by
    rw [← Nat.mul_assoc, Nat.div_mul_cancel qn, Nat.mul_div_cancel' (cdvd hn)]
    exact cdvd h
  have pq := hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left kp z)
  rcases pq with hdiv | hdiv
  · have h' := (Nat.dvd_prime hq).mp hdiv
    have := hp.two_le
    omega
  · exact hdiv

theorem unique {B n p q : ℕ} (hn : n ∈ Icc 2 B) (hp : p ∈ ((Icc 2 B).filter Nat.Prime)) (hq : q ∈ ((Icc 2 B).filter Nat.Prime))
    (np : ¬ p ∣ ((Icc 2 B).lcm id) / n) (nq : ¬ q ∣ ((Icc 2 B).lcm id) / n) : p = q := by
  have pn : p ∣ n := by by_contra h; exact np (off hp hn h)
  have qn : q ∣ n := by by_contra h; exact nq (off hq hn h)
  have pp := (mem_filter.mp hp).2
  have qp := (mem_filter.mp hq).2
  rcases lt_trichotomy p q with h|h|h
  · exact (np (smaller hn pp qp h qn)).elim
  · exact h
  · exact (nq (smaller hn qp pp h pn)).elim

lemma scale {B p D : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 2 B) (all : ∀ n ∈ Icc 2 B, n ∣ D)
    (good : p ∣ ∑ n ∈ S, ((Icc 2 B).lcm id) / n) :
    p ∣ ∑ n ∈ S, D / n := by
  have hh : ((Icc 2 B).lcm id) ∣ D := lcm_dvd (f := id) all
  obtain ⟨c,rfl⟩ := hh
  have e : (∑ n ∈ S, ((Icc 2 B).lcm id) * c / n) = c * ∑ n ∈ S, ((Icc 2 B).lcm id) / n := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [Nat.mul_comm (((Icc 2 B).lcm id)), Nat.mul_div_assoc c (cdvd (hs hi))]
  rw [e]
  exact dvd_mul_of_dvd_right good c

lemma keep {B p D : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 2 B)
    (zero : ∀ n ∈ Icc 2 B, ¬ p ∣ n → p ∣ D / n)
    (good : p ∣ ∑ n ∈ S, D / n) :
    p ∣ ∑ n ∈ S.filter (fun n => p ∣ n), D / n := by
  rw [← sum_filter_add_sum_filter_not S (fun n => p ∣ n)] at good
  exact (Nat.dvd_add_iff_left (dvd_sum (fun n hn =>
    zero n (hs (mem_filter.mp hn).1) (mem_filter.mp hn).2))).mpr good

lemma lift {A B : ℕ} (ha : 2 ≤ A) : Icc A B ⊆ Icc 2 B :=
  fun _ hn => mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩

lemma necessary {A B : ℕ} (ha : 2 ≤ A) (ob : (
    ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
      ∀ W : ℕ → Finset ℕ,
        (∀ p ∈ P, W p ⊆ Finset.Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
          p ∣ (∑ n ∈ W p, D / n)) →
        ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ B ∧ p ∈ P ∧ q ∈ P ∧
          p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q)) : ¬ (
    ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      ((Icc 2 B).filter Nat.Prime).lcm id ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n) := by
  rintro ⟨S,sub,hit,divs⟩
  have good (p : ℕ) (hp : p ∈ (Icc 2 B).filter Nat.Prime) :
      p ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n :=
    dvd_trans (dvd_lcm (f := id) hp) divs
  obtain ⟨P,D,all,rows,no⟩ := ob
  let W : ℕ → Finset ℕ := fun p : ℕ => S.filter (fun n => p ∣ n)
  have login : ∀ p ∈ P, W p ⊆ Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
      p ∣ (∑ n ∈ W p, D / n) := by
    intro p h
    obtain ⟨pp,_,zero⟩ := rows p h
    refine ⟨fun _ hn => sub (mem_filter.mp hn).1,fun _ hn => (mem_filter.mp hn).2,?_⟩
    by_cases pb : p ≤ B
    · have ss : S ⊆ Icc 2 B := fun _ hn => lift ha (sub hn)
      exact keep ss zero (scale ss all (good p (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,pb⟩,pp⟩)))
    · have he : W p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hh,pn⟩ := mem_filter.mp hn
        obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hh)
        exact pb ((Nat.le_of_dvd (by omega) pn).trans hi)
      rw [he,sum_empty]
      exact dvd_zero _
  obtain ⟨j,p,q,hl,hr,_,_,pj,qj,np,nq⟩ := no W login
  rcases hit j hl hr with h|h
  · exact np (mem_filter.mpr ⟨h,pj⟩)
  · exact nq (mem_filter.mpr ⟨h,qj⟩)

/-- All effective row choices can be glued. Unconstrained positions are filled. -/
theorem sufficient {A B : ℕ} (ha : 2 ≤ A) (bad : ¬ (
    ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      ((Icc 2 B).filter Nat.Prime).lcm id ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n)) : (
    ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
      ∀ W : ℕ → Finset ℕ,
        (∀ p ∈ P, W p ⊆ Finset.Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
          p ∣ (∑ n ∈ W p, D / n)) →
        ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ B ∧ p ∈ P ∧ q ∈ P ∧
          p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q) := by
  classical
  refine ⟨((Icc 2 B).filter Nat.Prime),((Icc 2 B).lcm id),fun _ hn => cdvd hn,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,cdvd (mem_filter.mp hp).1,fun _ hn => off hp hn⟩
  intro W legal
  by_contra fail
  apply bad
  let needed (n : ℕ) := ∀ p ∈ ((Icc 2 B).filter Nat.Prime), ¬ p ∣ ((Icc 2 B).lcm id) / n → n ∈ W p
  let S := (Icc A B).filter needed
  have missing (n : ℕ) (hn : n ∈ Icc A B) (no : n ∉ S) :
      ∃ p ∈ ((Icc 2 B).filter Nat.Prime), p ∣ n ∧ n ∉ W p := by
    by_contra h
    apply no
    refine mem_filter.mpr ⟨hn,?_⟩
    intro p hp active
    by_contra nw
    have pn : p ∣ n := by by_contra z; exact active (off hp (lift ha hn) z)
    exact h ⟨p,hp,pn,nw⟩
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · intro j hl hr
    by_contra miss
    obtain ⟨p,hp,pj,np⟩ := missing j (mem_Icc.mpr ⟨hl,by omega⟩) (fun h => miss (Or.inl h))
    obtain ⟨q,hq,qj,nq⟩ := missing (j+1) (mem_Icc.mpr ⟨by omega,hr⟩) (fun h => miss (Or.inr h))
    exact fail ⟨j,p,q,hl,hr,hp,hq,pj,qj,np,nq⟩
  apply Finset.lcm_dvd
  intro p hp
  let active := fun n : ℕ => ¬ p ∣ ((Icc 2 B).lcm id) / n
  have eq : S.filter active = (W p).filter active := by
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn,h⟩
      exact ⟨(mem_filter.mp hn).2 p hp h,h⟩
    · rintro ⟨hn,h⟩
      have hi := (legal p hp).1 hn
      refine ⟨mem_filter.mpr ⟨hi,?_⟩,h⟩
      intro q hq hq'
      rwa [← unique (lift ha hi) hp hq h hq']
  have outside (T : Finset ℕ) : p ∣ ∑ n ∈ T.filter (fun n => ¬ active n), ((Icc 2 B).lcm id) / n :=
    dvd_sum fun _ hn => not_not.mp (mem_filter.mp hn).2
  have sum := (legal p hp).2.2
  rw [← sum_filter_add_sum_filter_not (W p) active] at sum
  rw [← sum_filter_add_sum_filter_not S active,eq]
  exact (Nat.dvd_add_iff_left (outside S)).mp ((Nat.dvd_add_iff_left (outside (W p))).mpr sum)

/-- The two tests agree on each fixed span. -/
theorem characterization {A B : ℕ} (ha : 2 ≤ A) :
    (∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
      ∀ W : ℕ → Finset ℕ,
        (∀ p ∈ P, W p ⊆ Finset.Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
          p ∣ (∑ n ∈ W p, D / n)) →
        ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ B ∧ p ∈ P ∧ q ∈ P ∧
          p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q) ↔
    ¬ (∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      ((Icc 2 B).filter Nat.Prime).lcm id ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n) := ⟨necessary ha, sufficient ha⟩

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 := by
  intro finite remaining A B ha ab large mass
  apply sufficient ha
  rcases le_or_gt (1000000 * B) (1077718 * 2 ^ 14961) with e|e
  · exact finite A B ha ab large (Or.inl e) mass
  by_cases h : 10^4999 ≤ B ∧ B < 10^5004
  · exact finite A B ha ab large (Or.inr h) mass
  · exact remaining A B ha ab e (by omega) mass

end OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2
