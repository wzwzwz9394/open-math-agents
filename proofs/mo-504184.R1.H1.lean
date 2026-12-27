import OMAReductions.R_mo_504184_R1

/-! The witness `k = 30004`: it is not divisible by three and `30004 ^ 2 + 1` is prime, which
the kernel checks by trial division by every `m < 30030` (in blocks of 1001). -/

theorem OMA.solution : OMA.R_mo_504184_R1.H1 := by
  have h : ∀ j ∈ List.range 30, ∀ i ∈ List.range 1001, 2 ≤ 1001 * j + i →
      ¬1001 * j + i ∣ 30004 ^ 2 + 1 := by
    decide +kernel
  refine ⟨30004, by norm_num, by norm_num, Nat.prime_def_le_sqrt.mpr ⟨by norm_num, fun m h2 hm hd => ?_⟩⟩
  have := hm.trans_lt (Nat.sqrt_lt'.mpr (by norm_num : 30004 ^ 2 + 1 < 30030 ^ 2))
  have e := Nat.div_add_mod m 1001
  exact h (m / 1001) (List.mem_range.mpr (by omega)) (m % 1001) (List.mem_range.mpr (by omega)) (by omega)
    (by rwa [e])
