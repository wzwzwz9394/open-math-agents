import OMAReductions.R_mo_196563_R1

open OMA.S_mo_196563

theorem OMA.solution : OMA.R_mo_196563_R1.H1 := by
  intro f
  refine ⟨?_, fun hker a b hab => ?_⟩
  · rintro ⟨k, hk, hiter⟩
    have hlinv : Function.LeftInverse ((f : G → G)^[k - 1]) f := by
      intro x
      have hsucc : (k - 1) + 1 = k := by omega
      have hval := congrFun hiter x
      rw [← hsucc, Function.iterate_succ_apply] at hval
      exact hval
    exact hlinv.injective
  · have hmem : a * b⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    rw [hker, Subgroup.mem_bot] at hmem
    exact mul_inv_eq_one.mp hmem
