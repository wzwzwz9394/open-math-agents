import OMAReductions.R_oeis_a323594_R1

open OMA.S_oeis_a323594

private lemma isTerm_iff (p : ℕ) :
    IsTerm p ↔ (p.Prime ∧ p % 3 = 1 ∧ orderOf (3 : ZMod p) = p - 1) := by
  unfold IsTerm
  have h27 : (27 : ZMod p) = (3 : ZMod p) ^ 3 := by norm_num
  constructor
  · rintro ⟨hp, hord3, hord27⟩
    refine ⟨hp, ?_, hord3⟩
    rw [h27, orderOf_pow' (3 : ZMod p) (by omega), hord3] at hord27
    have hne1 : Nat.gcd (p - 1) 3 ≠ 1 := fun hg => hord27 (by rw [hg, Nat.div_one])
    have hd3_not : ¬ (3 ∣ p) := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 3 hd with h | h
      · omega
      · subst h
        have h0 : (3 : ZMod 3) = 0 := by decide
        rw [h0, orderOf_zero] at hord3
        omega
    have hmod_ne0 : p % 3 ≠ 0 := fun h0 => hd3_not (Nat.dvd_of_mod_eq_zero h0)
    by_contra hne_mod1
    have hmod2 : p % 3 = 2 := by omega
    have hcop : Nat.gcd (p - 1) 3 = 1 := by
      have hrem : (p - 1) % 3 = 1 := by omega
      rw [Nat.gcd_comm, Nat.gcd_rec, hrem]; decide
    exact hne1 hcop
  · rintro ⟨hp, hmod1, hord3⟩
    refine ⟨hp, hord3, ?_⟩
    rw [h27, orderOf_pow' (3 : ZMod p) (by omega), hord3]
    have hp4 : 4 ≤ p := by have := hp.two_le; omega
    have hd3 : 3 ∣ p - 1 := ⟨(p - 1) / 3, by omega⟩
    have hgcd3 : Nat.gcd (p - 1) 3 = 3 := Nat.gcd_eq_right hd3
    rw [hgcd3]
    omega

private lemma term7 : IsTerm 7 := by
  rw [isTerm_iff]
  refine ⟨by norm_num, by omega, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) (fun q hqp hqd => ?_)
  have hle : q ≤ 6 := Nat.le_of_dvd (by omega) hqd
  have hge := hqp.two_le
  have hc : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · norm_num at hqp
  · norm_num at hqd
  · norm_num at hqp

theorem OMA.solution : OMA.R_oeis_a323594_R1.H1 := by
  have hc7 : count 7 = 1 := by
    classical
    unfold count
    have hset : (Finset.range 8).filter IsTerm = {7} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, ht⟩
        rw [isTerm_iff] at ht
        rcases ht with ⟨hp, hmod1, _⟩
        have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num at hp
        · norm_num at hp
        · omega
        · omega
        · norm_num at hp
        · omega
        · norm_num at hp
        · rfl
      · rintro rfl; exact ⟨by omega, term7⟩
    rw [hset, Finset.card_singleton]
  exact ⟨isTerm_iff, hc7, fun h2 => (Filter.tendsto_add_atTop_iff_nat 8).mp h2⟩
