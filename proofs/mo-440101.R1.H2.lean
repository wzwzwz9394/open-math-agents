import OMAReductions.R_mo_440101_R1

-- Credit: @vika527
-- Original submission: @MonMothma1ABY, https://github.com/lefttosolve2/open-math-agents/pull/367749
/-
Credit: @MonMothma1ABY. Source: IGT's question
https://mathoverflow.net/questions/440101, stated by @petepp2 and
reduced by @bigdegenenergy in #365181.
-/
-- Credit: @xterLeVrai (shortening)

open Monoid in
theorem OMA.solution : OMA.R_mo_440101_R1.H2 := by
  intro F _ e G _ f fin compat cover wf H proper hzero
  obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  obtain ⟨i, a, rfl⟩ := cover g
  let P (n : ℕ) : Σ n, Subgroup (F n) := ⟨n, H.comap (f n)⟩
  obtain ⟨_, ⟨j, rfl⟩, hm⟩ := (wf i a).has_min _ (Set.range_nonempty P)
  have := fin j
  obtain ⟨x, hx⟩ := exponent_eq_zero_iff_forall.mp hzero
    (exponent (P j).2) (exponent_pos.mpr .of_finite)
  obtain ⟨n, b, hb⟩ := cover x
  -- Only the new index must dominate i, so minimize over the full range.
  let k := i + j + n + 1
  refine hm (P k) (Set.mem_range_self k) ⟨show i ≤ k by omega, show j < k by omega, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    change f j z ∈ H at hz
    simpa only [P, Subgroup.mem_comap, compat] using hz
  · simpa only [P, Subgroup.mem_comap, compat] using hg
  intro hd
  let y := e n k (by omega) b
  have hy : f k y = x := (compat _ _ _ b).trans hb
  have h := exponent_dvd_iff_forall_pow_eq_one.mp hd
    ⟨y, show f k y ∈ H by rw [hy]; exact x.property⟩
  apply hx
  apply Subtype.ext
  simpa only [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one, hy] using
    congrArg (fun z : (P k).2 => f k z) h
