import OMAReductions.R_oeis_a257313_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a257313_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a257313
open scoped Classical
noncomputable section


/-- Least prime in one specific residue class with varying modulus. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ p : ℕ, p.Prime → T < p →
    ∃ q : ℕ, q.Prime ∧ 3*p ∣ q+8 ∧ q+8 ≤ p*p

/-- Local greedy invariant: follow one common odd prime per edge.
Only the candidates using that prime are needed. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1) ∧ ∃ f : ℕ → ℕ, ∀ n ≥ 2,
    (f n).Prime ∧ f n ≠ 2 ∧ f n ∣ a (n+1) ∧ 0 < a (n+1) ∧ f n ∣ a n ∧
    ∀ q : ℕ, q.Prime → f n ∣ q+8 → (∀ k ≥ 1, a k ≠ q+8) → a (n+1) ≤ q+8

-- Dirichlet argument adapted from @hiromarukai-maker's R1.spread.
private lemma candidate (p B : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ 3*p ∣ q+8 ∧ B < q+8 := by
  have : NeZero (3 * p) := ⟨Nat.mul_ne_zero (by decide) hp.ne_zero⟩
  have c8 : Nat.Coprime 8 p :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2))
  have hu : IsUnit (-8 : ZMod (3 * p)) := by
    have h := (ZMod.isUnit_iff_coprime 8 (3 * p)).2
      (Nat.Coprime.mul_right (by decide) c8)
    exact (by exact_mod_cast h : IsUnit (8 : ZMod (3 * p))).neg
  by_contra! missing
  apply Nat.infinite_setOfPred_prime_and_eq_mod hu
  apply (Set.finite_Iic B).subset
  rintro q ⟨hq,he⟩
  have dvd : 3*p ∣ q+8 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [he]
    ring
  have := missing q hq dvd
  change q ≤ B
  omega

theorem main : H1 → H2 → OMA.R_oeis_a257313_R1_H2_R1.H1 := by
  rintro ⟨T,short⟩ ⟨inj,f,edge⟩ N
  by_contra! stop
  let B := T + ∑ k ∈ range N, a k
  have unseen (m : ℕ) (hm : 3 ∣ m) (big : B < m) : ∀ k ≥ 1, a k ≠ m := by
    rintro k _ rfl
    by_cases h : k < N
    · have le : a k ≤ ∑ j ∈ range N, a j :=
        single_le_sum (f:=a) (fun j _ => Nat.zero_le _) (mem_range.mpr h)
      unfold B at big
      omega
    exact stop k (by omega) hm
  have point (p : ℕ) : ∃ R : ℕ, ∀ n ≥ 2, f n = p → a (n+1) ≤ R := by
    by_cases ok : p.Prime ∧ p ≠ 2
    · obtain ⟨q,hq,dvd,gt⟩ := candidate p B ok.1 ok.2
      refine ⟨q+8, fun n hn eq => ?_⟩
      apply (edge n hn).2.2.2.2.2 q hq
      · rw [eq]
        exact dvd_trans (dvd_mul_left _ _) dvd
      exact unseen _ (dvd_trans (dvd_mul_right _ _) dvd) gt
    refine ⟨0, fun n hn eq => ?_⟩
    subst p
    exact (ok ⟨(edge n hn).1,(edge n hn).2.1⟩).elim
  choose R bound using point
  let D := f 2 + ∑ p ∈ range (B+1), R p
  have small (n : ℕ) (hn : 2 ≤ n) (h : f n ≤ B) : a (n+1) ≤ D := by
    have le : R (f n) ≤ ∑ p ∈ range (B+1), R p :=
      single_le_sum (f:=R) (fun j _ => Nat.zero_le _) (mem_range.mpr (by omega))
    exact (bound (f n) n hn rfl).trans (le.trans (Nat.le_add_left _ _))
  have large (n : ℕ) (hn : 2 ≤ n) (h : B < f n) : a (n+1) ≤ f n*f n := by
    obtain ⟨hp,_,_,_,_,greedy⟩ := edge n hn
    obtain ⟨q,hq,dvd,le⟩ := short (f n) hp (by unfold B at h; omega)
    have g : f n ∣ q+8 := dvd_trans (dvd_mul_left _ _) dvd
    have : f n ≤ q+8 := Nat.le_of_dvd (by omega) g
    exact (greedy q hq g (unseen _ (dvd_trans (dvd_mul_right _ _) dvd) (by omega))).trans le
  have bounded (n : ℕ) (hn : 2 ≤ n) : f n ≤ D := by
    induction n,hn using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ n hn ih =>
      obtain ⟨hp,_,hd,pos,_,_⟩ := edge n hn
      obtain ⟨hr,_,_,_,dr,_⟩ := edge (n+1) (by omega)
      by_cases h : f n ≤ B
      · exact (Nat.le_of_dvd pos dr).trans (small n hn h)
      by_cases eq : f n = f (n+1)
      · exact eq ▸ ih
      have prod := ((Nat.coprime_primes hp hr).2 eq).mul_dvd_of_dvd_of_dvd hd dr
      have le := (Nat.le_of_dvd pos prod).trans (large n hn (by omega))
      exact (le_of_mul_le_mul_left le hp.pos).trans ih
  obtain ⟨i,j,lt,eq⟩ := (Set.finite_Iic (D+D*D)).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => a (n+2+1)) (by
      intro n
      change a (n+2+1) ≤ D+D*D
      have h := bounded (n+2) (by omega)
      rcases le_or_gt (f (n+2)) B with lo | hi
      · exact (small (n+2) (by omega) lo).trans (Nat.le_add_right _ _)
      exact (large (n+2) (by omega) hi).trans
        ((Nat.mul_le_mul h h).trans (Nat.le_add_left _ _)))
  have clash : i+2+1 = j+2+1 := inj (by simp) (by simp) eq
  omega

end
end OMA.R_oeis_a257313_R1_H2_R1_H1_R1
