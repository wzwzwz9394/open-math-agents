import OMAReductions.R_oeis_a247556_R1_H2_R1

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_oeis_a247556_R1_H2_R1.H1 := by
  intro f g hg half inc
  rw [IsEquivalent, isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (half.and (inc (ε/8) (by positivity)))
  -- Pay for the finite initial segment with a fixed additive constant.
  let E := fun n => |f n - g n| - ε/2 * g n
  obtain ⟨k, _, hk⟩ := exists_max_image (range (N+1)) E ⟨N, mem_range.mpr (by omega)⟩
  have bound (n : ℕ) : |f n - g n| ≤ ε/2 * g n + E k := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n ≤ N
      · have hb := hk n (mem_range.mpr (by omega))
        exact sub_le_iff_le_add'.mp hb
      obtain ⟨ha,hb⟩ := hN n (by omega)
      have hd := ih (n/2) (by omega)
      rw [abs_le] at hb hd ⊢
      have hh := mul_le_mul_of_nonneg_left ha hε.le
      constructor <;> linarith
  filter_upwards [hg.eventually (eventually_ge_atTop (E k / (ε/2))),
    hg.eventually (eventually_ge_atTop 0)] with n hn hn'
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn']
  exact (bound n).trans (by linarith [(div_le_iff₀ (by positivity : 0 < ε/2)).mp hn])
