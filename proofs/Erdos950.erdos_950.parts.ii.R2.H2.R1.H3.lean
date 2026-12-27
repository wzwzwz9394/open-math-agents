import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1.H3 := by
  intro s n hd hp
  have bound : ∀ d ∈ s, d ≤ n := by
    intro d h
    have := (hp d h).pos
    omega
  have sub : s.image (fun d => n - d) ⊆ (range n).filter Prime := by
    intro p him
    obtain ⟨d, h, rfl⟩ := mem_image.mp him
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.sub_lt (lt_of_lt_of_le (hd d h)
      (bound d h)) (hd d h)), (hp d h).prime⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · rw [sum_image]
    · apply le_of_eq
      refine sum_congr rfl fun d h => ?_
      rw [Nat.cast_sub (bound d h), sub_sub_cancel]
    · intro a ha b hb he
      have := bound a ha
      have := bound b hb
      change n - a = n - b at he
      omega
  · intro p h _
    have hpn := mem_range.mp (mem_filter.mp h).1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpn.le))
