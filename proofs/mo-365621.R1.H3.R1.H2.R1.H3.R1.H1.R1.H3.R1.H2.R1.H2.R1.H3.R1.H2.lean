import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-! Proof of `mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2`:
Landau's cosine-to-L^1 Farey discrepancy inequality via roots-of-unity cosine orthogonality
and the 1-Lipschitz bound for `Real.cos`.
Credit: @Matrikzin -/

namespace Mo365621FareyH2

open scoped BigOperators

private lemma sum_cos_roots_of_unity {K : ℕ} (hK : 2 ≤ K) :
    ∑ i : Fin K, Real.cos (2 * Real.pi * (((i.val + 1 : ℕ) : ℝ) / (K : ℝ))) = 0 := by
  let ζ : ℂ := Complex.exp ((2 * Real.pi / (K : ℝ) : ℝ) * Complex.I)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hζK : ζ ^ K = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : (K : ℂ) * (((2 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hKne]
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro heq
    have hre : ζ.re = 1 := by rw [heq]; simp
    have hcos : Real.cos (2 * Real.pi / (K : ℝ)) = 1 := by
      rw [← Complex.exp_ofReal_mul_I_re]
      exact hre
    have hlt : 0 < 2 * Real.pi / (K : ℝ) := by positivity
    have hle : 2 * Real.pi / (K : ℝ) ≤ Real.pi := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      rw [div_le_iff₀ hKpos]
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / (K : ℝ)) < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hlt.le, hle⟩ hlt
      simpa using this
    linarith
  have hsumC : ∑ i : Fin K, ζ ^ (i.val + 1) = 0 := by
    have hgeom : (∑ i ∈ Finset.range K, ζ ^ i) * (ζ - 1) = ζ ^ K - 1 :=
      geom_sum_mul ζ K
    rw [hζK, sub_self] at hgeom
    have hsum0 : ∑ i ∈ Finset.range K, ζ ^ i = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
    calc ∑ i : Fin K, ζ ^ (i.val + 1)
        = ∑ i ∈ Finset.range K, ζ ^ (i + 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ (i + 1)) K]
      _ = ζ * ∑ i ∈ Finset.range K, ζ ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_succ']
      _ = 0 := by rw [hsum0, mul_zero]
  have hre_sum : (∑ i : Fin K, ζ ^ (i.val + 1)).re = 0 := by rw [hsumC]; simp
  rw [Complex.re_sum] at hre_sum
  convert hre_sum using 2 with i
  dsimp [ζ]
  rw [← Complex.exp_nat_mul]
  have harg : ((i.val + 1 : ℕ) : ℂ) * (((2 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * (((i.val + 1 : ℕ) : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma sum_list_eq_sum_fin (L : List ℚ) (g : ℚ → ℝ) :
    (L.map g).sum = ∑ i : Fin L.length, g (L[i]) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change g a + ∑ i : Fin t.length, g t[i] = ∑ i : Fin (t.length + 1), g (a :: t)[i]
    rw [Fin.sum_univ_succ]
    rfl

private lemma sum_toFinset_eq_sum_map (L : List ℚ) (hnod : L.Nodup) (g : ℚ → ℝ) :
    ∑ x ∈ L.toFinset, g x = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnod
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnod.1]),
      List.map_cons, List.sum_cons, ih hnod.2]

private lemma sum_finset_eq_sum_sort (F : Finset ℚ) (g : ℚ → ℝ) :
    ∑ x ∈ F, g x = ∑ i : Fin (F.sort (· ≤ ·)).length, g ((F.sort (· ≤ ·))[i]) := by
  have hnod : (F.sort (· ≤ ·)).Nodup := F.sort_nodup (· ≤ ·)
  have htoF : (F.sort (· ≤ ·)).toFinset = F := by
    ext x; simp
  calc ∑ x ∈ F, g x
      = ∑ x ∈ (F.sort (· ≤ ·)).toFinset, g x := by rw [htoF]
    _ = ∑ i : Fin (F.sort (· ≤ ·)).length, g ((F.sort (· ≤ ·))[i]) := by
        rw [sum_toFinset_eq_sum_map _ hnod, sum_list_eq_sum_fin]

end Mo365621FareyH2

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro N hN
  let F : Finset ℚ := (Finset.Icc 1 N).biUnion fun q =>
    ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)
  let L : List ℚ := F.sort (· ≤ ·)
  have h1mem : (1 : ℚ) ∈ F := by
    refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by decide⟩, ?_⟩
    norm_num
  have hhalfmem : (1 / 2 : ℚ) ∈ F := by
    refine Finset.mem_biUnion.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, hN⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩, ?_⟩
    norm_num
  have hLlen : 2 ≤ L.length := by
    have hcard : 2 ≤ F.card :=
      Finset.one_lt_card.mpr ⟨1, h1mem, 1 / 2, hhalfmem, by norm_num⟩
    simpa [L, Finset.length_sort] using hcard
  have hsum_eq : ∑ r ∈ F, Real.cos (2 * Real.pi * (r : ℝ)) =
      ∑ i : Fin L.length, Real.cos (2 * Real.pi * ((L[i] : ℚ) : ℝ)) :=
    Mo365621FareyH2.sum_finset_eq_sum_sort F (fun r => Real.cos (2 * Real.pi * (r : ℝ)))
  have hzero : ∑ i : Fin L.length,
      Real.cos (2 * Real.pi * (((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ))) = 0 :=
    Mo365621FareyH2.sum_cos_roots_of_unity hLlen
  change |∑ r ∈ F, Real.cos (2 * Real.pi * (r : ℝ))| ≤
    2 * Real.pi * ∑ i : Fin L.length, |((L[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)|
  rw [hsum_eq, ← sub_zero (∑ i : Fin L.length, Real.cos (2 * Real.pi * ((L[i] : ℚ) : ℝ))),
    ← hzero, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc |∑ i : Fin L.length, (Real.cos (2 * Real.pi * ((L[i] : ℚ) : ℝ)) -
          Real.cos (2 * Real.pi * (((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ))))|
      ≤ ∑ i : Fin L.length, |Real.cos (2 * Real.pi * ((L[i] : ℚ) : ℝ)) -
          Real.cos (2 * Real.pi * (((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin L.length,
          2 * Real.pi * |((L[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |Real.cos (2 * Real.pi * ((L[i] : ℚ) : ℝ)) -
                Real.cos (2 * Real.pi * (((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)))|
            ≤ |2 * Real.pi * ((L[i] : ℚ) : ℝ) -
                2 * Real.pi * (((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ))| :=
              Real.abs_cos_sub_cos_le _ _
          _ = |2 * Real.pi * (((L[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ))| := by
              congr 1; ring
          _ = 2 * Real.pi * |((L[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)| := by
              rw [abs_mul, abs_of_pos (by positivity)]
