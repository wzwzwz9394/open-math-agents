import OMAReductions.R_oeis_a224418_R2_H2_R1

/-! A nontrivial coprime factorization gives a nonconstant idempotent
residue. Its monic remainder is fixed by the q-power map, contradicting
the assumed fixed-point condition. -/

open Polynomial

theorem OMA.solution : OMA.R_oeis_a224418_R2_H2_R1.H1 := by
  intro q hq f hf hdeg hs hfix
  rcases irreducible_or_factor (not_isUnit_of_natDegree_pos f hdeg) with h | ⟨a,b,ha,hb,h⟩
  · exact h
  have hcop : IsCoprime a b := by
    apply IsRelPrime.isCoprime
    intro d hda hdb
    apply hs
    rw [h]
    exact mul_dvd_mul hda hdb
  obtain ⟨u,v,huv⟩ := hcop
  let e := (u*a) %ₘ f
  have hd : f ∣ e - u*a := dvd_modByMonic_sub _ _
  have ea : a ∣ e := by
    have h' := dvd_add ((show a ∣ f from ⟨b,h⟩).trans hd) (dvd_mul_left a u)
    simpa using h'
  have eb : b ∣ e-1 := by
    have h' := dvd_sub ((show b ∣ f from ⟨a,by rw [h,mul_comm]⟩).trans hd) (dvd_mul_left b v)
    rwa [sub_sub,huv] at h'
  have poweq : f ∣ e^q-e := by
    rw [h]
    apply (show IsCoprime a b from ⟨u,v,huv⟩).mul_dvd
    · exact dvd_sub (dvd_pow ea hq.out.ne_zero) ea
    · have h' := dvd_sub (eb.trans (sub_dvd_pow_sub_pow e 1 q)) eb
      simpa using h'
  have hne : f ≠ 1 := by intro hf1; simp [hf1] at hdeg
  obtain ⟨c,hc⟩ := hfix e (natDegree_modByMonic_lt _ hf hne) poweq
  by_cases h0 : c = 0
  · rw [hc,h0,map_zero,zero_sub] at eb
    exact (hb (isUnit_of_dvd_one (dvd_neg.mp eb))).elim
  · rw [hc] at ea
    have hunit := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0)
    exact (ha (isUnit_of_dvd_one (ea.trans hunit.dvd))).elim
