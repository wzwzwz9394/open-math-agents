import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R2

-- Credit: @MonMothma1ABY

/-!
# Concentration at a balanced split and the number of restrictions

Fixing the set of partners of half of the men is weaker than fixing their
matching. First find one popular choice of that set. Then choose a most
popular split with few distinct matchings on the chosen half. Inside this
class, Cauchy-Schwarz gives many ordered pairs agreeing on that half.
The two estimates concern different counts and need not use the same split.
-/

namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R2_H3_R1

open StableMarriage IrvingLeather
open scoped Classical

/-- A balanced split of a market fixes which half of the women are
matched to a particular half of the men, without fixing any partners.
In some full-support maximizer at arbitrarily large dyadic sizes, one
such split retains all but a subexponential factor of the matchings. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∀ K : ℕ, ∃ k ≥ K,
    let n := 2 ^ k
    ∃ q : Profile (2*n),
      (∀ i j, ∃ a : Matching (2*n), IsStable q a ∧ a i = j) ∧
      (∀ p : Profile (2*n), (∀ i j, ∃ a : Matching (2*n), IsStable p a ∧ a i = j) →
        numStableMatchings p ≤ numStableMatchings q) ∧
      ∃ s t : Finset (Fin (2*n)), s.card = n ∧ t.card = n ∧
        let T := Finset.univ.filter (fun a : Matching (2*n) =>
          IsStable q a ∧ ∀ i ∈ s, a i ∈ t)
        (numStableMatchings q ^ 2) ^ (r*2) ≤ 2^n * (T.card ^ 2) ^ (r*2)

/-- Complexity within a most frequent balanced split. For sufficiently
large sizes, in each full-support maximizer one can orient and choose
a most frequent split so that the distinct restrictions to its first
half cost at most a subexponential factor over the Irving-Leather count.
This is a bound on distinct maps, regardless of their multiplicities. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ K : ℕ, ∀ k ≥ K,
    let n := 2 ^ k
    ∀ q : Profile (2*n),
      (∀ i j, ∃ a : Matching (2*n), IsStable q a ∧ a i = j) →
      (∀ p : Profile (2*n), (∀ i j, ∃ a : Matching (2*n), IsStable p a ∧ a i = j) →
        numStableMatchings p ≤ numStableMatchings q) →
      ∃ s t : Finset (Fin (2*n)), s.card = n ∧ t.card = n ∧
        let B := fun u v : Finset (Fin (2*n)) =>
          Finset.univ.filter (fun a : Matching (2*n) =>
            IsStable q a ∧ ∀ i ∈ u, a i ∈ v)
        (∀ u v : Finset (Fin (2*n)), u.card = n → v.card = n →
          (B u v).card ≤ (B s t).card) ∧
        ((B s t).image (fun a => fun i : ↥s => a i.val)).card ^ (r*2) ≤
          2^n * irvingLeatherCount k ^ (r*2)

open Finset

/-- Count pairs that lie in a common fiber by finite Cauchy-Schwarz. -/
lemma half_collision_bound {α β : Type} [DecidableEq β] (T : Finset α) (f : α → β) :
    T.card ^ 2 ≤ (T.image f).card * ((T ×ˢ T).filter (fun z => f z.1 = f z.2)).card := by
  classical
  let C := T.image f
  let F := fun b => T.filter fun x => f x = b
  let A := (T ×ˢ T).filter fun z => f z.1 = f z.2
  have hm : ∀ x ∈ T, f x ∈ C := fun x hx => mem_image_of_mem _ hx
  have hc : T.card = ∑ b ∈ C, (F b).card := by
    exact Finset.card_eq_sum_card_fiberwise hm
  have hp : A.card = ∑ b ∈ C, (F b).card ^ 2 := by
    have ha : ∀ z ∈ A, f z.1 ∈ C := by
      intro z hz
      exact hm _ (mem_product.mp (mem_filter.mp hz).1).1
    rw [Finset.card_eq_sum_card_fiberwise ha]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext z
    simp only [A, F, mem_filter, mem_product]
    grind
  change T.card ^ 2 ≤ C.card * A.card
  rw [hc, hp]
  simpa using (sq_sum_le_card_mul_sum_sq (s := C) (f := fun b => (F b).card))

/-- Square the requested inequality and spend one copy of the slack on
the frequency of the split and the other on its restriction count. -/
lemma combine_half_bounds {r n m a t l c : ℕ}
    (hfreq : (m ^ 2) ^ (r*2) ≤ 2^n * (t ^ 2) ^ (r*2))
    (hlabels : l ^ (r*2) ≤ 2^n * a ^ (r*2))
    (hpairs : t ^ 2 ≤ l * c) :
    (m ^ 2)^r ≤ 2^n * (a*c)^r := by
  have hsq : ((m ^ 2)^r)^2 ≤ (2^n * (a*c)^r)^2 := by
    rw [← pow_mul]
    calc
      _ ≤ 2^n * (t ^ 2) ^ (r*2) := hfreq
      _ ≤ 2^n * (l*c) ^ (r*2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpairs _)
      _ = 2^n * (l ^ (r*2) * c ^ (r*2)) := by rw [mul_pow]
      _ ≤ 2^n * (2^n * a ^ (r*2) * c ^ (r*2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlabels)
      _ = _ := by rw [mul_pow (2^n), ← pow_mul (a*c), mul_pow a]; ring
  by_contra! h
  exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left h (by decide))

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_growth_rate_R2.H3 := by
  classical
  intro freq labels r hr K
  obtain ⟨K', hlate⟩ := labels r hr
  obtain ⟨k,hk,q,hq,hmax,u,v,hu,hv,hfreq⟩ := freq r hr (max K K')
  obtain ⟨s,t,hs,_,hbest,hlabels⟩ := hlate k (le_trans (le_max_right _ _) hk) q hq hmax
  let n := 2 ^ k
  let B := fun x y : Finset (Fin (2*n)) =>
    Finset.univ.filter (fun a : Matching (2*n) =>
      IsStable q a ∧ ∀ i ∈ x, a i ∈ y)
  let T := B s t
  let f := fun a : Matching (2*n) => fun i : ↥s => a i.val
  let A := {z : Matching (2*n) × Matching (2*n) |
    IsStable q z.1 ∧ IsStable q z.2 ∧ ∀ i ∈ s, z.1 i = z.2 i}
  have hpairs : T.card ^ 2 ≤ (T.image f).card * A.ncard := by
    refine (half_collision_bound T f).trans ?_
    apply Nat.mul_le_mul_left
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    intro z hz
    obtain ⟨hz,heq⟩ := mem_filter.mp (Finset.mem_coe.mp hz)
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact ⟨(mem_filter.mp ha).2.1, (mem_filter.mp hb).2.1,
      fun i hi => congrFun heq ⟨i,hi⟩⟩
  refine ⟨k,le_trans (le_max_left _ _) hk,q,s,hs,hq,?_⟩
  intro p hp
  have hsize : (B u v).card ≤ T.card := hbest u v hu hv
  have hfreq' : (numStableMatchings p ^ 2) ^ (r*2) ≤ 2^n * (T.card ^ 2) ^ (r*2) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (hmax p hp) _) _).trans
      (hfreq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hsize _) _)))
  exact combine_half_bounds hfreq' hlabels hpairs

end OMA.R_IrvingLeather_irving_leather_growth_rate_R2_H3_R1
