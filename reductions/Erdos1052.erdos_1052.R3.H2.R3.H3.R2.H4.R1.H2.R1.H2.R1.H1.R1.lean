import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Counting the simple outside primes by endpoints and path length

Draw an arrow p → q on the simple outside primes S if q divides 1+p.
An arrow strictly decreases its label. There may be many outgoing
arrows, but the assigned uniqueness assumption gives at most one
incoming arrow. Following arrows therefore locates each prime by
a terminal prime and a distance, even if there is branching.

A terminal prime p is exactly one for which every prime divisor of
1+p lies in the exceptional set B = n.primeFactors ∖ S. Indeed 1+p
divides 2*n by the unitary perfect identity, and 2 divides n.
The exceptional set has size at most 301+R. Conversely a prime with
this support condition has no outgoing arrow.

The two proposed uniform estimates are for these restricted endpoints
and for a single path, respectively. Both remain open. The implication
below gives the explicit product of the two bounds, independently
of the number of branches along a path.

Related work: @lania980 considers covers by divisibility paths of
full prime powers in Paths.md. Here we count simple primes only,
without assuming a fixed number of paths or a defect bound.
-- Source: https://gist.github.com/lania980/9a48976afd8a1b3933863102d2422960/5e73191167c22d8860208e26e557f7151029a88d
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H2_R1_H1_R1

open Finset

/-- Uniform count of simple outside primes p whose successor p+1 has
all its prime factors in a prescribed small support. -/
def H1 : Prop :=
  ∀ R : ℕ, ∃ C : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    let Y := (2 ^ n.factorization 2 + 1).primeFactors
    let U := (n.primeFactors.erase 2) \ Y
    let S := U.filter (fun q => n.factorization q = 1)
    Y.card ≤ 300 → (U.filter (fun q => 2 ≤ n.factorization q)).card ≤ R →
    ∀ B : Finset ℕ, B ⊆ n.primeFactors → B.card ≤ 301 + R →
      (S.filter (fun p => (1+p).primeFactors ⊆ B)).card ≤ C

/-- Uniform length bound for one path. A path with m edges has m+1 vertices. -/
def H2 : Prop :=
  ∀ R : ℕ, ∃ C : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    let Y := (2 ^ n.factorization 2 + 1).primeFactors
    let U := (n.primeFactors.erase 2) \ Y
    let S := U.filter (fun q => n.factorization q = 1)
    Y.card ≤ 300 → (U.filter (fun q => 2 ≤ n.factorization q)).card ≤ R →
    ∀ (m : ℕ) (f : ℕ → ℕ),
      (∀ i ≤ m, f i ∈ S) → (∀ i < m, f (i+1) ∣ 1 + f i) → m < C

lemma reach_terminal (S T : Finset ℕ)
    (nextStep : ∀ p ∈ S, p ∉ T → ∃ q ∈ S, q < p ∧ q ∣ 1 + p)
    (p : ℕ) (hp : p ∈ S) :
    ∃ (m : ℕ) (f : ℕ → ℕ), f 0 = p ∧ f m ∈ T ∧
      (∀ i ≤ m, f i ∈ S) ∧ (∀ i < m, f (i+1) ∣ 1 + f i) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases ht : p ∈ T
    · exact ⟨0, fun _ => p, rfl, ht, fun _ _ => hp, fun _ he => by omega⟩
    obtain ⟨q,hq,hlt,hd⟩ := nextStep p hp ht
    obtain ⟨m,f,hf,ht',inside,edges⟩ := ih q hlt hq
    let g : ℕ → ℕ := fun i => Nat.casesOn i p f
    refine ⟨m+1,g,rfl,ht',?_,?_⟩
    · rintro (_ | i) hi
      · exact hp
      exact inside i (by omega)
    · rintro (_ | i) hi
      · change f 0 ∣ 1+p
        rwa [hf]
      exact edges i (by omega)

lemma same_start (S : Finset ℕ)
    (uniq : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ 1+p → q ∣ 1+r → p = r)
    (m : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i ≤ m, f i ∈ S) (hg : ∀ i ≤ m, g i ∈ S)
    (ef : ∀ i < m, f (i+1) ∣ 1 + f i) (eg : ∀ i < m, g (i+1) ∣ 1 + g i)
    (he : f m = g m) : f 0 = g 0 := by
  induction m with
  | zero => exact he
  | succ m ih =>
    have eq := uniq (f (m+1)) (hf _ le_rfl) (f m) (hf _ (by omega))
      (g m) (hg _ (by omega)) (ef m (by omega)) (by rw [he]; exact eg m (by omega))
    exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
      (fun i hi => ef i (by omega)) (fun i hi => eg i (by omega)) eq

lemma count_paths (S T : Finset ℕ) (H : ℕ)
    (nextStep : ∀ p ∈ S, p ∉ T → ∃ q ∈ S, q < p ∧ q ∣ 1+p)
    (uniq : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ 1+p → q ∣ 1+r → p = r)
    (height : ∀ (m : ℕ) (f : ℕ → ℕ),
      (∀ i ≤ m, f i ∈ S) → (∀ i < m, f (i+1) ∣ 1 + f i) → m < H) :
    S.card ≤ H * T.card := by
  classical
  have locate (p : ℕ) : ∃ b : ℕ × ℕ, p ∈ S → b ∈ range H ×ˢ T ∧
      ∃ f : ℕ → ℕ, f 0 = p ∧ f b.1 = b.2 ∧
        (∀ i ≤ b.1, f i ∈ S) ∧ (∀ i < b.1, f (i+1) ∣ 1 + f i) := by
    by_cases hp : p ∈ S
    · obtain ⟨m,f,hf,ht,inside,edges⟩ := reach_terminal S T nextStep p hp
      exact ⟨(m,f m), fun _ =>
        ⟨mem_product.mpr ⟨mem_range.mpr (height m f inside edges),ht⟩,
          f,hf,rfl,inside,edges⟩⟩
    exact ⟨(0,0),fun h => (hp h).elim⟩
  choose b hb using locate
  suffices S.card ≤ (range H ×ˢ T).card by simpa using this
  apply card_le_card_of_injOn b (fun p hp => (hb p hp).1)
  intro p hp r hr h
  have hbp := (hb p hp).2
  rw [h] at hbp
  obtain ⟨f,hf,hf',fi,fe⟩ := hbp
  obtain ⟨g,hg,hg',gi,ge⟩ := (hb r hr).2
  exact hf.symm.trans ((same_start S uniq _ f g fi gi fe ge (hf'.trans hg'.symm)).trans hg)

lemma smaller {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hd : q ∣ 1 + p) : q < p := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hd
  have hne : q ≠ p := by
    rintro rfl
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl q)).mpr hd
    exact hq.not_dvd_one h1
  have hn : q ≠ 1+p := by
    intro h
    have ev : 2 ∣ q := by
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
      exact ⟨k+1, by omega⟩
    have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ev
    have := hp.two_le
    omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro ends lengths K R hK _
  obtain ⟨T,hT⟩ := ends R
  obtain ⟨H,hH⟩ := lengths R
  refine ⟨H*T, ?_⟩
  intro n hn ha bal _ hY hr _ unique
  let Y := (2 ^ n.factorization 2 + 1).primeFactors
  let U := (n.primeFactors.erase 2) \ Y
  let S := U.filter (fun q => n.factorization q = 1)
  let D := U.filter (fun q => 2 ≤ n.factorization q)
  let B := n.primeFactors \ S
  let E := S.filter (fun p => (1+p).primeFactors ⊆ B)
  have ys : Y.card ≤ 300 := hY.trans hK
  have bs : B ⊆ n.primeFactors := sdiff_subset
  have bsmall : B.card ≤ 301+R := by
    have sub : B ⊆ insert 2 (Y ∪ D) := by
      intro p hp
      obtain ⟨hnp,hs⟩ := mem_sdiff.mp hp
      by_cases he : p = 2
      · exact mem_insert.mpr (Or.inl he)
      refine mem_insert.mpr (Or.inr (mem_union.mpr ?_))
      by_cases hy : p ∈ Y
      · exact Or.inl hy
      have hu : p ∈ U := mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,hnp⟩,hy⟩
      have hne : n.factorization p ≠ 1 := fun h => hs (mem_filter.mpr ⟨hu,h⟩)
      have pos := (Nat.prime_of_mem_primeFactors hnp).factorization_pos_of_dvd
        hn.ne' (Nat.dvd_of_mem_primeFactors hnp)
      exact Or.inr (mem_filter.mpr ⟨hu,by omega⟩)
    have hs : D.card ≤ R := hr
    have h1 := card_le_card sub
    have h2 := card_insert_le 2 (Y ∪ D)
    have h3 := card_union_le Y D
    omega
  have smallEnd : E.card ≤ T := hT n hn ha bal ys hr B bs bsmall
  have data (p : ℕ) (hp : p ∈ S) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    obtain ⟨hu,e⟩ := mem_filter.mp hp
    obtain ⟨he,hp'⟩ := mem_erase.mp (mem_sdiff.mp hu).1
    exact ⟨hp',he,e⟩
  have nextStep : ∀ p ∈ S, p ∉ E → ∃ q ∈ S, q < p ∧ q ∣ 1+p := by
    intro p hp he
    have hns : ¬ (1+p).primeFactors ⊆ B := fun hs => he (mem_filter.mpr ⟨hp,hs⟩)
    obtain ⟨q,hq,hb⟩ := Finset.not_subset.mp hns
    obtain ⟨pp,p2,pe⟩ := data p hp
    have qp := Nat.prime_of_mem_primeFactors hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have hprod : 1+p ∣ 2*n := by
      have h := dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) pp
      rw [bal,pe,pow_one] at h
      exact h
    have qn : q ∣ n := by
      rcases qp.dvd_mul.mp (qd.trans hprod) with hd | hd
      · have eq := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp hd
        rw [eq]
        by_contra h
        have := Nat.factorization_eq_zero_of_not_dvd h
        omega
      exact hd
    have qs : q ∈ S := by
      by_contra h
      exact hb (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,hn.ne'⟩,h⟩)
    exact ⟨q,qs,smaller (Nat.prime_of_mem_primeFactors pp) qp p2 qd,qd⟩
  have uniq : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ 1+p → q ∣ 1+r → p = r := by
    intro q hq p hp r hr'
    exact unique q hq p (data p hp).1 (data p hp).2.2 r (data r hr').1 (data r hr').2.2
  exact (count_paths S E H nextStep uniq (hH n hn ha bal ys hr)).trans
    (Nat.mul_le_mul_left H smallEnd)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1_H2_R1_H1_R1
