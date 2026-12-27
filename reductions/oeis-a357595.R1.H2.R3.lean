import OMAReductions.R_oeis_a357595_R1

-- Reduction oeis-a357595.R1.H2.R3 of step oeis-a357595.R1.H2
-- Credit: @bjquinn
-- Source: https://oeis.org/A357595
-- Uses @perturbedmuffin's prefix invariants (#147748), @TheBeems's
-- eventual lower bound (#285010), and the missing-value argument
-- from @Harry-Jing's note #3099419.

/-!
At time i put u = i+2, H = i+1+a i, w = a (i+1), x = a (i+2).
The next sum is J = u+w. Look for x = k*q with q prime, u near x
and H near 2*x. There is no condition on the intervening value w.

If k stays missing, H and J eventually avoid all factors of k. Hence
q divides J. Even a large jump to w is impossible if the fraction w/H
has small reduced numerator and denominator. Indeed, for v*w = r*H
with v dividing H, the two multiples v*J and (v+2*r)*x of q must be
closer than q and thus equal. This forces k to divide v*J, a contradiction.

H1 supplies endpoint pairs. H2 controls large jumps from typical sums
whose ratios have no small representation. Neither estimate is proved here.
-/

namespace OMA.R_oeis_a357595_R1_H2_R3

open Finset OMA.S_oeis_a357595 OMA.R_oeis_a357595_R1
open scoped Classical

/-- For each fixed k, a positive fraction on the prime-count scale of
pairs meet arbitrarily fine tolerances, at arbitrarily late scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 100 < k → ∃ b : ℕ, ∀ B M : ℕ, ∃ N ≥ M,
    ((Icc 2 N).filter Nat.Prime).card ≤ b *
      ((Ico N (2*N)).filter fun i =>
        let x := a (i+2)
        ∃ q : ℕ, q.Prime ∧ x = k*q ∧
          4*B*Nat.dist (i+2) x < q ∧
          4*B*Nat.dist (i+1+a i) (2*x) < q).card

/-- Among steps from sums near twice the index, jumps of a fixed
relative size with large reduced ratios are sparse on the prime scale. -/
def H2 : Prop :=
  ∀ L b : ℕ, ∃ B ≥ 1, ∃ M : ℕ, ∀ N ≥ M,
    b * ((Ico N (2*N)).filter fun i =>
      let H := i+1+a i
      let u := i+2
      let w := a (i+1)
      B*Nat.dist H (2*u) ≤ u ∧ u ≤ L*Nat.dist w u ∧
      ¬ ∃ r v : ℕ, r ≤ B ∧ v ≤ B ∧ v ∣ H ∧ v*w = r*H).card <
        ((Icc 2 N).filter Nat.Prime).card

section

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/386659c078f96795619fa7d923154ae6fcff2c09/reductions/oeis-a357595.R1.H2.R1.lean
-- Credit: @TheBeems
private lemma eventually_above (m : ℕ) : ∃ M : ℕ, ∀ n ≥ M, m < a n := by
  induction m with
  | zero => exact ⟨0, fun n _ => a_pos n⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases h : ∃ j, a j = m + 1
    · obtain ⟨j, hj⟩ := h
      refine ⟨max M (j + 1), fun n hn => ?_⟩
      have hmn := hM n (le_trans (le_max_left _ _) hn)
      have hjn : j + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hne : a n ≠ m + 1 := by
        intro heq
        have : n = j := a_inj (heq.trans hj.symm)
        omega
      omega
    · refine ⟨M, fun n hn => ?_⟩
      have hmn := hM n hn
      have hne : a n ≠ m + 1 := fun heq => h ⟨n, heq⟩
      omega


private lemma avoid {k : ℕ} (hk : 1 < k) (mk : ¬ ∃ j, a j = k) :
    ∃ M, ∀ i ≥ M, k.Coprime (i+1+a i) := by
  obtain ⟨M,hM⟩ := eventually_above k
  refine ⟨M+k, fun i hi => ?_⟩
  have pos := Nat.gcd_pos_of_pos_left (i+1+a i) (by omega : 0 < k)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra ne
  rcases (greedy i).2 k (by omega) (hM (i+1) (by omega)) (by omega) with h | h
  · obtain ⟨j,_,e⟩ := prefixWitness h
    exact mk ⟨j,e⟩
  · omega

private lemma near {a b q : ℕ} (ha : q ∣ a) (hb : q ∣ b)
    (h : Nat.dist a b < q) : a = b := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := hb
  rw [Nat.dist_mul_left] at h
  by_cases e : s = t
  · rw [e]
  · have hv := Nat.mul_le_mul_left q (show 1 ≤ Nat.dist s t from Nat.dist_pos_of_ne e)
    omega

private lemma approx {X Y B q : ℕ} (h : 4*B*Nat.dist X Y < q)
    {v : ℕ} (hv : v ≤ B) : 4*Nat.dist (v*X) (v*Y) < q := by
  rw [Nat.dist_mul_left, ← Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)) h

private lemma rational_jump {k q x u w H B : ℕ}
    (hk : 1 < k) (e : x = k*q)
    (hu : 4*B*Nat.dist u x < q) (hh : 4*B*Nat.dist H (2*x) < q)
    (ck : k.Coprime H) (cj : k.Coprime (u+w)) (dj : q ∣ u+w) :
    ¬ ∃ r v : ℕ, r ≤ B ∧ v ≤ B ∧ v ∣ H ∧ v*w = r*H := by
  rintro ⟨r,v,hr,hv,vd,eq⟩
  have eq' : v*(u+w) = (v+2*r)*x := by
    apply near (dvd_mul_of_dvd_right dj v)
      (dvd_mul_of_dvd_right (show q ∣ x by rw [e]; exact dvd_mul_left _ _) (v+2*r))
    have a := approx hu hv
    have b := approx hh hr
    rw [Nat.mul_add,eq,Nat.add_mul,show 2*r*x = r*(2*x) by ring]
    simp only [Nat.dist] at a b ⊢
    omega
  have div : k ∣ v*(u+w) := by rw [eq',e]; exact dvd_mul_of_dvd_right (dvd_mul_right k q) _
  exact hk.ne' (((Nat.Coprime.of_dvd_right vd ck).mul_right cj).eq_one_of_dvd div)

private lemma bounds {k q x u w H B : ℕ}
    (hk : 1 < k) (hb : 1 ≤ B) (e : x = k*q)
    (hu : 4*B*Nat.dist u x < q) (hh : 4*B*Nat.dist H (2*x) < q)
    (cj : k.Coprime (u+w)) (dj : q ∣ u+w) :
    B*Nat.dist H (2*u) ≤ u ∧ u ≤ 4*k*Nat.dist w u := by
  have a := approx hu hb
  rw [one_mul,one_mul] at a
  have uq : u ≤ 2*k*q ∧ q ≤ u := by
    have le := Nat.mul_le_mul_right q (show 2 ≤ k by omega)
    rw [Nat.mul_assoc]
    simp only [Nat.dist] at a
    omega
  constructor
  · have d : Nat.dist H (2*u) ≤ Nat.dist H (2*x) + 2*Nat.dist u x := by
      simp only [Nat.dist]
      omega
    have h := Nat.mul_le_mul_left B d
    rw [Nat.mul_add,show B*(2*Nat.dist u x) = 2*(B*Nat.dist u x) by ring] at h
    rw [Nat.mul_assoc] at hh hu
    omega
  · by_contra! bad
    have close : 2*Nat.dist w u < q := by
      by_contra! far
      have lb := Nat.mul_le_mul_left (2*k) far
      rw [show 2*k*(2*Nat.dist w u) = 4*k*Nat.dist w u by ring] at lb
      omega
    have eq : u+w = 2*x := by
      apply near dj (dvd_mul_of_dvd_right (show q ∣ x by rw [e]; exact dvd_mul_left _ _) 2)
      simp only [Nat.dist] at a close ⊢
      omega
    have d : k ∣ u+w := by rw [eq,e]; exact dvd_mul_of_dvd_right (dvd_mul_right k q) _
    exact hk.ne' (cj.eq_one_of_dvd d)

end

theorem main : H1 → H2 → OMA.R_oeis_a357595_R1.H2 := by
  intro pairs jumps k hk
  by_contra miss
  obtain ⟨M,hM⟩ := avoid (by omega) miss
  obtain ⟨b,hb⟩ := pairs k hk
  obtain ⟨B,hB,T,hT⟩ := jumps (4*k) b
  obtain ⟨N,hN,lo⟩ := hb B (M+T)
  apply (hT N (by omega)).not_ge
  refine lo.trans (Nat.mul_le_mul_left b (card_le_card ?_))
  intro i hi
  obtain ⟨hr,q,hq,e,du,dh⟩ := mem_filter.mp hi
  have hl := (mem_Ico.mp hr).1
  have ch := hM i (by omega)
  have cj := hM (i+1) (by omega)
  have dj : q ∣ i+2+a (i+1) := by
    have g := (greedy (i+1)).1
    rw [e] at g
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt g)
    have dp := dvd_trans hd (Nat.gcd_dvd_right _ _)
    rcases hp.dvd_mul.mp (dvd_trans hd (Nat.gcd_dvd_left _ _)) with pk | pq
    · exact (hp.ne_one (Nat.eq_one_of_dvd_coprimes cj pk dp)).elim
    · rw [← (Nat.prime_dvd_prime_iff_eq hp hq).mp pq]
      exact dp
  have facts := bounds (by omega) hB e du dh cj dj
  exact mem_filter.mpr ⟨hr,facts.1,facts.2,rational_jump (by omega) e du dh ch cj dj⟩

end OMA.R_oeis_a357595_R1_H2_R3
