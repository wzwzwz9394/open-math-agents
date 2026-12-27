import OMAReductions.R_oeis_a357595_R1

-- Reduction oeis-a357595.R1.H2.R2 of step oeis-a357595.R1.H2
-- Credit: @bjquinn
-- Source: https://oeis.org/A357595
-- Uses the prefix invariants of @perturbedmuffin in #147748.
-- The multiple count and the observation about repeated prime targets in
-- @TheBeems's #285010 motivate the argument for arbitrary missing factors.

/-!
Consider the integers through N absent from the first 2N terms. Compare
their composite part to the primes through N. Separately, look for delayed
values on smaller scales, discounting those often attained as exact sums.

The bridge is finite. If k < y are both absent but k*y has appeared, every
one of 2*y, ..., k*y was selected at a step with exact sum y. This includes
the case of composite y. Thus a missing k sends each lightly visited hole
on the smaller scale to a distinct missing composite on the larger scale.
Neither estimate below assumes a distribution of the sums modulo primes.
-/

namespace OMA.R_oeis_a357595_R1_H2_R2

open Finset OMA.S_oeis_a357595 OMA.R_oeis_a357595_R1

/-- The number of missing composites is little-oh of the prime count. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    b * ((Icc 2 N).filter fun z => ¬ z.Prime ∧ z ∉ pre (2*N)).card <
      ((Icc 2 N).filter Nat.Prime).card

/-- At each fixed shrinkage k, arbitrarily late scales have a positive
proportion (relative to the prime count) of still missing values y > k
up to N/k with fewer than k-1 occurrences as exact sums. -/
def H2 : Prop :=
  ∀ k : ℕ, 100 < k → ∃ b : ℕ, ∀ M : ℕ, ∃ N ≥ M,
    ((Icc 2 N).filter Nat.Prime).card ≤ b *
      ((Icc (k+1) (N/k)).filter fun y =>
        y ∉ pre (2*N) ∧ ((range y).filter fun i => i+1+a i = y).card < k-1).card

section

private lemma seed : a 0 = 1 := by simp [a, pre, OMA.S_oeis_a357595.next]

private lemma prefixWitness {n z : ℕ} (h : z ∈ pre n) : ∃ i < n, a i = z := by
  induction n with
  | zero => simp [pre] at h
  | succ n ih =>
    rw [pre_succ, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,h.symm⟩

private lemma greedy (i : ℕ) :
    1 < Nat.gcd (a (i+1)) (i+1+a i) ∧
    ∀ z, 0 < z → z < a (i+1) → 1 < Nat.gcd z (i+1+a i) →
      z ∈ pre (i+1) ∨ z = i+1+a i := by
  have hl := (inv (i+1)).2.2
  have hn : pre (i+1) ≠ [] := by intro h; simp [h] at hl
  have hd : (pre (i+1)).getLastD 0 = a i := by
    rw [pre_succ]
    exact List.getLastD_concat
  have hj : 2 ≤ (pre (i+1)).length + (pre (i+1)).getLastD 0 := by
    rw [hl,hd]
    have := a_pos i
    omega
  have h := Nat.sInf_mem (adm_nonempty (pre (i+1)) hj)
  rw [hl,hd] at h
  have e : a (i+1) = sInf {z : ℕ | 0 < z ∧ z ∉ pre (i+1) ∧
      z ≠ i+1+a i ∧ 1 < Nat.gcd z (i+1+a i)} := by
    change OMA.S_oeis_a357595.next (pre (i+1)) = _
    unfold OMA.S_oeis_a357595.next
    rw [if_neg hn,hl,hd]
  rw [e]
  refine ⟨h.2.2.2, ?_⟩
  intro z hz hlt hg
  by_contra! hbad
  exact hlt.not_ge (Nat.sInf_le ⟨hz,hbad.1,hbad.2,hg⟩)

private lemma shared {t j : ℕ} (h : 1 < Nat.gcd t j) (u : ℕ) (hu : 0 < u) :
    1 < Nat.gcd (t*u) j := by
  have d := Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left t j) (dvd_mul_right t u))
    (Nat.gcd_dvd_right t j)
  have ht : 0 < t ∨ 0 < j := by
    by_contra! f
    simp [show t = 0 by omega, show j = 0 by omega] at h
  apply h.trans_le
  apply Nat.le_of_dvd _ d
  rcases ht with ht | hj
  · exact Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ht hu)
  · exact Nat.gcd_pos_of_pos_right _ hj

/-- If t shares the incoming sum, the multiplier of t cannot exceed the
one-based index. The seed 1 pays for the single excluded candidate. -/
private lemma multiplier {i t y : ℕ} (ht : 1 < t) (hy : 0 < y)
    (e : a (i+1) = t*y) (g : 1 < Nat.gcd t (i+1+a i)) : y ≤ i+2 := by
  let s := (Ico 1 y).image fun u => t*u
  have nh : 1 ∉ s := by
    intro h
    obtain ⟨u, hu, he⟩ := mem_image.mp h
    have := Nat.le_of_dvd (by omega : 0 < t*u) (dvd_mul_right t u)
    omega
  have sub : insert 1 s ⊆ insert (i+1+a i) (pre (i+1)).toFinset := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_insert_of_mem (List.mem_toFinset.mpr (seed ▸
        a_mem_pre (show 0 < i+1 by omega)))
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hl⟩ := mem_Ico.mp hu
    have h := (greedy i).2 _ (Nat.mul_pos (by omega : 0 < t) hp)
      (e.symm ▸ Nat.mul_lt_mul_of_pos_left hl (by omega : 0 < t)) (shared g u hp)
    exact mem_insert.mpr (h.symm.imp_right List.mem_toFinset.mpr)
  have hc := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_insert_of_notMem nh] at hc
  unfold s at hc
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left
    (by omega : 0 < t) h), Nat.card_Ico] at hc
  have := (List.toFinset_card_le (pre (i+1))).trans (inv _).2.2.le
  omega

private lemma factor {i t y : ℕ} (ht : 1 < t) (hy : 1 < y)
    (e : a (i+1) = t*y) :
    1 < Nat.gcd t (i+1+a i) ∨ 1 < Nat.gcd y (i+1+a i) := by
  have h := (greedy i).1
  rw [e] at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  have dj := dvd_trans hd (Nat.gcd_dvd_right _ _)
  rcases hp.dvd_mul.mp (dvd_trans hd (Nat.gcd_dvd_left _ _)) with dt | dy
  · exact Or.inl (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _
      (by omega : 0 < t)) (Nat.dvd_gcd dt dj)))
  · exact Or.inr (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _
      (by omega : 0 < y)) (Nat.dvd_gcd dy dj)))

private lemma excluded {i t y n : ℕ} (ht : 1 < t) (hy : 1 < y)
    (e : a (i+1) = t*y) (hi : i+1 < n) (miss : y ∉ pre n)
    (g : 1 < Nat.gcd y (i+1+a i)) : i+1+a i = y := by
  have lt : y < a (i+1) := by
    rw [e]
    simpa using Nat.mul_lt_mul_of_pos_right ht (by omega : 0 < y)
  rcases (greedy i).2 _ (by omega : 0 < y) lt g with h | h
  · obtain ⟨j,hj,hj'⟩ := prefixWitness h
    exact (miss (hj' ▸ a_mem_pre (show j < n by omega))).elim
  · exact h.symm

/-- When both factors are missing, the larger factor must be the
excluded value. Each intervening multiple requires its own exclusion. -/
private lemma repeated {n k y : ℕ} (hk : 1 < k) (hy : k < y)
    (mk : k ∉ pre n) (my : y ∉ pre n) (appears : k*y ∈ pre n) :
    k-1 ≤ ((range y).filter fun i => i+1+a i = y).card := by
  have yp : 0 < y := by omega
  obtain ⟨j,hj,e⟩ := prefixWitness appears
  cases j with
  | zero =>
    rw [seed] at e
    have := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < k) yp) (dvd_mul_right k y)
    omega
  | succ i =>
    have ji : i+1+a i = y := by
      rcases factor hk (by omega) e with g | g
      · have eq := excluded (by omega) hk (e.trans (Nat.mul_comm _ _)) hj mk g
        have := multiplier hk yp e g
        have := a_pos i
        omega
      · exact excluded hk (by omega) e hj my g
    have ix : i+2 ≤ y := by have := a_pos i; omega
    let sums := (range y).filter fun u => u+1+a u = y
    have sub : ((Icc 2 k).image fun t => t*y) ⊆ sums.image (fun u => a (u+1)) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨htp,htk⟩ := mem_Icc.mp ht
      rcases htk.eq_or_lt with rfl | hlt
      · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ji⟩,e⟩
      have gt : y < t*y := by
        simpa using Nat.mul_lt_mul_of_pos_right (show 1 < t by omega) yp
      have glt : t*y < a (i+1) := by rw [e]; exact Nat.mul_lt_mul_of_pos_right hlt yp
      have g : 1 < Nat.gcd (t*y) (i+1+a i) := by
        rw [ji,Nat.gcd_eq_right (dvd_mul_left _ _)]
        omega
      have mem := ((greedy i).2 _ (by omega : 0 < t*y) glt g).resolve_right (by omega)
      obtain ⟨j',hj',e'⟩ := prefixWitness mem
      cases j' with
      | zero => rw [seed] at e'; omega
      | succ u =>
        have ju : u+1+a u = y := by
          rcases factor (by omega) (by omega) e' with gu | gu
          · have := multiplier (by omega) yp e' gu
            omega
          · exact excluded (by omega) (by omega) e' (by omega) my gu
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),ju⟩,e'⟩
    have h := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ (fun _ _ e' => Nat.eq_of_mul_eq_mul_right yp e'),
        Nat.card_Icc] at h
    exact le_trans (by omega : k-1 ≤ k+1-2) h

end

theorem main : H1 → H2 → OMA.R_oeis_a357595_R1.H2 := by
  intro sparse delayed k hk
  by_contra absent
  obtain ⟨b,hb⟩ := delayed k hk
  obtain ⟨M,hM⟩ := sparse b
  obtain ⟨N,hN,lower⟩ := hb M
  have miss : k ∉ pre (2*N) := by
    intro h
    obtain ⟨i,_,e⟩ := prefixWitness h
    exact absent ⟨i,e⟩
  apply (hM N hN).not_ge
  refine lower.trans (Nat.mul_le_mul_left b ?_)
  apply card_le_card_of_injOn (fun y => k*y)
  · intro y hy
    obtain ⟨hr,my,lt⟩ := mem_filter.mp hy
    obtain ⟨gt,le⟩ := mem_Icc.mp hr
    have bound := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp le
    rw [Nat.mul_comm] at bound
    have ky := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < y))
      (dvd_mul_right k y)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by omega : 2 ≤ k*y),bound⟩,Nat.not_prime_mul
      (by omega) (by omega),fun h => lt.not_ge (repeated (by omega) gt miss my h)⟩
  · intro y _ z _ e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) e

end OMA.R_oeis_a357595_R1_H2_R2
