import OMAReductions.R_oeis_a103785_R1_H2_R1

namespace A103785PrimorialComplement

open OMA.S_oeis_a103785

private theorem factors_in_range {k n : ℕ} (hk : k < 2^n) :
    a019565 k = ∏ i ∈ (Finset.range n).filter (fun i => k/2^i%2=1), Nat.nth Nat.Prime i := by
  unfold a019565
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  have in_range (hb : k/2^i%2=1) : i < k+1 ∧ i < n := by
    have hki : 2^i ≤ k := by
      by_contra! h
      rw [Nat.div_eq_of_lt h] at hb
      omega
    refine ⟨i.lt_two_pow_self.trans_le (hki.trans (Nat.le_succ _)),?_⟩
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  exact ⟨fun h => ⟨(in_range h.2).2,h.2⟩,fun h => ⟨(in_range h.2).1,h.2⟩⟩

private theorem complement_bit {k n i : ℕ} (hk : k < 2^n) (hi : i < n) :
    ((2^n-1-k)/2^i)%2=1 ↔ k/2^i%2≠1 := by
  let B := (2 : ℕ)^i
  let A := (2 : ℕ)^(n-i)
  let q := k/B
  let r := k%B
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : A*B = 2^n := by
    dsimp [A,B]
    rw [← pow_add, Nat.sub_add_cancel hi.le]
  have hq : q < A := (Nat.div_lt_iff_lt_mul hB).mpr (by rwa [hpow])
  have hr : r < B := Nat.mod_lt _ hB
  have hkr : r+B*q=k := Nat.mod_add_div k B
  have hqA : A-1-q+q+1=A := by omega
  have hBq := congrArg (fun x : ℕ => B*x) hqA
  simp only [Nat.mul_add,Nat.mul_one] at hBq
  rw [mul_comm B A,hpow] at hBq
  have hc : 2^n-1-k = B-1-r+B*(A-1-q) := by omega
  have hd : (2^n-1-k)/B = A-1-q := by
    rw [hc,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (by omega : B-1-r < B),zero_add]
  have hmod : A%2=0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ (by omega : n-i ≠ 0))
  change ((2^n-1-k)/B)%2=1 ↔ q%2≠1
  rw [hd]
  omega

theorem solution : OMA.R_oeis_a103785_R1_H2_R1.H1 := by
  intro n k hk
  let c := 2^n-1-k
  let S := (Finset.range n).filter (fun i => k/2^i%2=1)
  let T := (Finset.range n).filter (fun i => c/2^i%2=1)
  let p := Nat.nth Nat.Prime
  have hc : c < 2^n := by dsimp [c]; omega
  have hS : a019565 k = ∏ i ∈ S, p i := factors_in_range hk
  have hT : a019565 c = ∏ i ∈ T, p i := factors_in_range hc
  change 0 < a019565 k ∧ a019565 c*a019565 k=(∏ i ∈ Finset.range n, p i) ∧
    Nat.Coprime (a019565 c) (a019565 k)
  rw [hS,hT]
  have hdis : Disjoint T S := Finset.disjoint_left.mpr fun i ht hs => by
    obtain ⟨hi,hbit⟩ := Finset.mem_filter.mp ht
    exact ((complement_bit hk (Finset.mem_range.mp hi)).mp hbit) (Finset.mem_filter.mp hs).2
  have hunion : T ∪ S = Finset.range n := by
    ext i
    constructor
    · intro hi
      exact (Finset.mem_union.mp hi).elim
        (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
    · intro hi
      by_cases h : k/2^i%2=1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hi,(complement_bit hk (Finset.mem_range.mp hi)).mpr h⟩)
  refine ⟨Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos),?_,?_⟩
  · rw [← Finset.prod_union hdis,hunion]
  · apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.prod_right
    intro j hj
    have hne : p i ≠ p j := by
      intro he
      have eq := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective he
      subst j
      exact Finset.disjoint_left.mp hdis hi hj
    apply (Nat.prime_nth_prime i).coprime_iff_not_dvd.mpr
    intro hd
    exact hne (((Nat.dvd_prime (Nat.prime_nth_prime j)).mp hd).resolve_left (Nat.prime_nth_prime i).ne_one)

end A103785PrimorialComplement

theorem OMA.solution : OMA.R_oeis_a103785_R1_H2_R1.H1 :=
  A103785PrimorialComplement.solution
