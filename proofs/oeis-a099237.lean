import OMAStatements.S_oeis_a099237
import Mathlib

open OMA.S_oeis_a099237 Finset
theorem E {p m N : ℕ} (hp : p.Prime) (h : p^m ∣ N+1) i (g : i < p^m) : (N.choose i : ZMod p) = (-1)^i := by
  induction' i with i k
  · simp
  · have := (ZMod.natCast_eq_zero_iff _ p).2 (not_not.1 fun t => Nat.not_dvd_of_pos_of_lt i.succ_pos g (hp.prime.pow_dvd_of_dvd_mul_left _ t (N.add_one_mul_choose_eq i ▸ h.mul_right _)))
    simp [Nat.choose_succ_succ] at this
    grind
theorem W {p m} (hp : p.Prime) : a (p^m) ≡ 1 [MOD p^m] ∧ (p ≠ 2 → a (p^m) ≡ 1 [MOD p^(m+1)]) := by
  have := Fact.mk hp
  obtain ⟨n,e⟩ := Nat.exists_eq_add_one.2 (pow_pos hp.pos m)
  have q := E hp e.dvd
  have F (i : Fin n) : ∃ D : ℕ, ((n+1)*(n-i)).choose (i+1) = (n+1)*D ∧ (D : ZMod p) = -(-1)^i.1 := by
    obtain ⟨i,g⟩ := i
    obtain ⟨N,r⟩ := Nat.exists_eq_add_one.2 (show 0 < (n+1)*(n-i) by simpa)
    have s := E hp (e ▸ r ▸ dvd_mul_right _ _ : p^m ∣ N+1) i (by omega)
    have c : (N+1).choose (i+1)*n.choose i = (n+1)*(n.choose (i+1)*N.choose i) := by
      apply Nat.eq_of_mul_eq_mul_left i.succ_pos
      grind [n.choose_succ_right_eq i,N.add_one_mul_choose_eq i]
    have ⟨D,d⟩ := hp.prime.pow_dvd_of_dvd_mul_right m (by simp [← ZMod.natCast_eq_zero_iff,q i (by omega)]) (e ▸ Dvd.intro _ c.symm)
    use D, r ▸ e ▸ d
    simp [d,e, mul_assoc] at c
    apply_fun (Nat.cast : _ → ZMod p) at c
    push_cast at c
    grind [neg_one_pow_eq_or (ZMod p) i]
  choose D d r using F
  have t : a (p^m) = 1+p^m*∑ i, D i := by
    rw [a,e,sum_range_succ,sum_range_succ',sum_range]
    simp [d,mul_sum,add_comm]
  use by simp [t,Nat.ModEq]
  intro h
  have ⟨c,l⟩ : p ∣ ∑ i, D i := by
    simp [← ZMod.natCast_eq_zero_iff,r,Fin.sum_univ_eq_sum_range (fun i => (-1:ZMod p)^i),neg_one_geom_sum]
    grind [e ▸ (hp.odd_of_ne_two h).pow (n:=m)]
  simp [t,l,Nat.ModEq,← mul_assoc,← pow_succ]
theorem OMA.solution : type_of% @OMA.S_oeis_a099237.main := by
  and_intros <;> grind [W,Nat.prime_two,Nat.prime_three]
