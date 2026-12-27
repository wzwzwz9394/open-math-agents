import OMAReductions.R_oeis_a401119_R1_H3_R1
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace A401119Inverse

open OMA.S_oeis_a401119

private theorem inverse_sum_times {K : Type*} [Field K] [CharP K 2]
    {a x : K} (hx : x ≠ 0) (hxa : x+a ≠ 0) :
    ((x+a)⁻¹ + x⁻¹) * (x*(x+a)) = a := by
  calc
    _ = x+(x+a) := by field_simp [hx,hxa]
    _ = a := CharTwo.add_cancel_left _ _

private theorem pair_card_bound {K : Type*} (x y : K) :
    ({x,y} : Set K).ncard ≤ 2 := by
  simpa only [Set.ncard_singleton] using Set.ncard_insert_le x ({y} : Set K)

private theorem inverse_upper {K : Type*} [Field K] [CharP K 2] [Finite K]
    (a b : K) (ha : a ≠ 0) :
    {x : K | (x+a)⁻¹+x⁻¹=b}.ncard ≤ 4 := by
  classical
  let S : Set K := {x : K | (x+a)⁻¹+x⁻¹=b}
  by_cases regular : ∃ t ∈ S, t ≠ 0 ∧ t ≠ a
  · obtain ⟨t,ht,ht0,hta⟩ := regular
    have ht1 : t+a ≠ 0 := fun h => hta (CharTwo.add_eq_zero.mp h)
    have hp : b*(t*(t+a))=a := by rw [← ht]; exact inverse_sum_times ht0 ht1
    have hb : b ≠ 0 := by
      intro hz
      exact ha (by simpa [hz, eq_comm] using hp)
    have sub : S ⊆ {0,a,t,t+a} := by
      intro x hx
      by_cases hx0 : x=0
      · simp [hx0]
      by_cases hxa : x=a
      · simp [hxa]
      have hx1 : x+a ≠ 0 := fun h => hxa (CharTwo.add_eq_zero.mp h)
      have prod : b*(x*(x+a))=a := by rw [← hx]; exact inverse_sum_times hx0 hx1
      have equal : x*(x+a)=t*(t+a) := mul_left_cancel₀ hb (prod.trans hp.symm)
      have vanish : (x-t)*(x+t+a)=0 := by linear_combination equal
      rcases mul_eq_zero.mp vanish with first | second
      · simp [sub_eq_zero.mp first]
      · have he : x=t+a := CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using second)
        simp [he]
    have hcard : ({0,a,t,t+a} : Set K).ncard ≤ 4 :=
      (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right (pair_card_bound t (t+a)) 1)) 1)
    exact (Set.ncard_le_ncard sub).trans hcard
  · have sub : S ⊆ {0,a} := by
      intro x hx
      by_contra hn
      exact regular ⟨x,hx,fun h => hn (by simp [h]),fun h => hn (by simp [h])⟩
    exact (Set.ncard_le_ncard sub).trans ((pair_card_bound 0 a).trans (by decide))

private theorem inverse_lower {K : Type*} [Field K] [CharP K 2] [Finite K]
    {u : K} (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) (hu₃ : u^3=1) :
    4 ≤ {x : K | (x+1)⁻¹+x⁻¹=1}.ncard := by
  classical
  have hu'₀ : u+1 ≠ 0 := fun h => hu₁ (CharTwo.add_eq_zero.mp h)
  have hu'₁ : u+1 ≠ 1 := by intro h; exact hu₀ (add_right_cancel (h.trans (zero_add _).symm))
  have hu' : u ≠ u+1 := by
    intro h
    exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero _).symm))
  have fact : (u-1)*(u^2+u+1)=0 := by linear_combination hu₃
  have quadratic := (mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr hu₁)
  have hprod : u*(u+1)=1 := by
    have e : (u^2+u : K) = 1 := CharTwo.add_eq_zero.mp quadratic
    calc
      u*(u+1) = u^2+u := by ring
      _ = 1 := e
  have hsol : (u+1)⁻¹+u⁻¹=1 := by
    simpa [hprod] using (inverse_sum_times (a:=1) hu₀ hu'₀)
  have hnext : (u+1+1)⁻¹+(u+1)⁻¹=1 := by
    rw [CharTwo.add_cancel_right, add_comm, hsol]
  have sub : ({0,1,u,u+1} : Set K) ⊆ {x : K | (x+1)⁻¹+x⁻¹=1} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · exact hsol
    · exact hnext
  have hcard : ({0,1,u,u+1} : Set K).ncard = 4 := by
    have h0 : (0 : K) ∉ ({1,u,u+1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zero_ne_one, hu₀.symm, hu'₀.symm⟩
    have h1 : (1 : K) ∉ ({u,u+1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hu₁.symm, hu'₁.symm⟩
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1, Set.ncard_pair hu']
  simpa only [hcard] using Set.ncard_le_ncard sub

private theorem cube_root (n : ℕ) (hn : 3 ≤ n) (he : Even n) :
    ∃ u : GaloisField 2 n, u ≠ 0 ∧ u ≠ 1 ∧ u^3=1 := by
  have dvd : 3 ∣ 2^n-1 := by
    obtain ⟨j,hj⟩ := he
    have h : (2:ℕ)^n%3=1 := by
      rw [show n=2*j by omega,pow_mul,Nat.pow_mod]
      norm_num
    omega
  have hc : Nat.card (GaloisField 2 n)ˣ = 2^n-1 := by
    rw [Nat.card_units, GaloisField.card 2 n (by omega)]
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G:=(GaloisField 2 n)ˣ)
    3 (by rw [hc]; exact dvd)
  let x : GaloisField 2 n := u
  have ho : orderOf x = 3 := orderOf_units.trans hu
  refine ⟨x,u.ne_zero,?_,by rw [← ho,pow_orderOf_eq_one]⟩
  intro hx
  have h3 : 1=3 := by simpa [hx] using ho
  omega

private theorem inverse_power (n : ℕ) (hn : 3 ≤ n) (x : GaloisField 2 n) :
    x^(2^n-2) = x⁻¹ := by
  have hpow : 8 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  by_cases hx : x=0
  · subst x
    simp [zero_pow (by omega : 2^n-2 ≠ 0)]
  · letI := Fintype.ofFinite (GaloisField 2 n)
    have hc : Fintype.card (GaloisField 2 n) = 2^n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n (by omega)]
    have he := FiniteField.pow_card_sub_one_eq_one x hx
    rw [hc, show 2^n-1=(2^n-2)+1 by omega,pow_succ] at he
    calc
      x^(2^n-2) = x^(2^n-2)*(x*x⁻¹) := by rw [mul_inv_cancel₀ hx,mul_one]
      _ = (x^(2^n-2)*x)*x⁻¹ := (mul_assoc _ _ _).symm
      _ = x⁻¹ := by rw [he,one_mul]

private theorem inverse_uniformity (n : ℕ) (hn : 3 ≤ n) (he : Even n) :
    diffUnif n (2^n-2) = 4 := by
  unfold diffUnif
  have h4 : 4 ∈ {m : ℕ | ∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
    m = {x : GaloisField 2 n | (x+a)^(2^n-2)+x^(2^n-2)=b}.ncard} := by
    obtain ⟨u,h0,h1,h3⟩ := cube_root n hn he
    refine ⟨1,one_ne_zero,1,?_⟩
    simp only [inverse_power n hn]
    exact le_antisymm (inverse_lower h0 h1 h3) (inverse_upper 1 1 one_ne_zero)
  apply le_antisymm
  · apply csSup_le ⟨4,h4⟩
    rintro m ⟨a,ha,b,rfl⟩
    simp only [inverse_power n hn]
    exact inverse_upper a b ha
  · apply le_csSup _ h4
    refine ⟨4, ?_⟩
    rintro m ⟨a,ha,b,rfl⟩
    simp only [inverse_power n hn]
    exact inverse_upper a b ha

end A401119Inverse

open OMA.S_oeis_a401119 in
theorem OMA.solution : OMA.R_oeis_a401119_R1_H3_R1.H1 := by
  intro n hn he
  have hpow : 8 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have hcop : Nat.gcd (2^n-2) (2^n-1) = 1 := by
    rw [show 2^n-1=(2^n-2)+1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  classical
  unfold a
  exact Finset.card_pos.mpr ⟨orbit n (2^n-2), Finset.mem_image.mpr
    ⟨2^n-2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,
      hcop, A401119Inverse.inverse_uniformity n hn he⟩, rfl⟩⟩
