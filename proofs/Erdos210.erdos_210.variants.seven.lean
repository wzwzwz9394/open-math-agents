import FormalConjectures.ErdosProblems.«210»

/-!
Kelly and Moser's seven-point example, in the coordinates of the official
incumbent. From @steveDOTdigital and the incumbent we retain the integer
configuration, the line parameter t/6 and the modular count. A pencil from one
outside point is covered by ordinary lines and the image of the whole complement.

For the upper bound we use all two-element subsets of the three diagonal
points P. Each other pair has more than two points satisfying the integer
line equations. Inject that whole set into the points on the real line.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1768ec63ac0914afad12a19777f698a98ccdcb84/proofs/Erdos210.erdos_210.variants.seven.lean (via LTS Wiki)
-- Source: https://doi.org/10.4153/CJM-1958-024-6

open EuclideanGeometry Finset Erdos210

abbrev P : Finset (ℤ × ℤ) := {(1,0), (0,1), (-1,-1)}
abbrev D := P ∪ {0, (-2,0), (0,-2), (2,2)}
noncomputable abbrev g (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.seven := by
  classical
  refine le_antisymm ?_ ((le_f_iff (by simp)).2 fun s hs hc => ?_)
  · have I : g.Injective := by intro i j; simp [g, Prod.ext_iff]
    refine (f_le (s := D.image g) (card_image_of_injective _ I) fun h => triangle_not_collinear
      (h.subset (by simp [Set.insert_subset_iff]))).trans
        (card_le_card_of_surjOn (s := P.powersetCard 2)
          (fun p => affineSpan ℝ ↑(p.image g)) fun l hl => ?_)
    simp only [mem_coe, mem_ordinaryLines, mem_image] at hl
    obtain ⟨⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, n, rfl⟩, c⟩ := hl
    refine ⟨{i,j}, (by decide +kernel : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
      #{k ∈ D | 0 < #{t ∈ Icc (-12 : ℤ) 18 | t*(j.1-i.1) = 6*(k.1-i.1) ∧
        t*(j.2-i.2) = 6*(k.2-i.2)}} ≤ 2 → {i,j} ∈ P.powersetCard 2) i hi j hj
        (mt (congrArg g) n) ((card_le_card_of_injOn g (fun k hk => ?_) I.injOn).trans c.le),
      by simp⟩
    obtain ⟨hk, c⟩ := mem_filter.1 hk
    obtain ⟨t, ht⟩ := card_pos.1 c
    obtain ⟨-, a, b⟩ := mem_filter.1 ht
    rify at a b
    exact mem_filter.2 ⟨mem_image_of_mem _ hk, mem_affineSpan_pair_iff_exists_lineMap_eq.2
      ⟨t/6, by ext x; fin_cases x <;> simp [AffineMap.lineMap_apply] <;> linarith⟩⟩
  · by_contra h
    have pos := (ordinaryLines_nonempty hc).card_pos
    let l (p : ℝ² × ℝ²) := line[ℝ, p.1, p.2]
    have o : ordinaryLines s = {L ∈ s.offDiag.image l | #{z ∈ s | z ∈ L} = 2} := by
      ext
      simp [ordinaryLines, l, and_assoc]
    -- As in the incumbent, each line contributes w(w−1) ordered pairs.
    have d : 3 ∣ ∑ L ∈ s.offDiag.image l, (#{p ∈ s.offDiag | l p = L} +
        if #{z ∈ s | z ∈ L} = 2 then 1 else 0) := dvd_sum fun L H => by
      obtain ⟨a, _, r⟩ := mem_image.1 H
      have e : {p ∈ s.offDiag | l p = L} = offDiag {z ∈ s | z ∈ L} := by
        subst r
        ext
        simp [l]
        grind [left_mem_affineSpan_pair, right_mem_affineSpan_pair,
          affineSpan_pair_eq_of_mem_of_mem_of_ne]
      rw [e, offDiag_card]
      refine (by decide : ∀ k < 8, k ≠ 5 → 3 ∣ k*k-k + if k = 2 then 1 else 0) _
        ((card_filter_le ..).trans_lt (by lia)) fun F => ?_
      -- Variant of the incumbent pencil argument. Counting the whole
      -- outside image suffices, even if it includes the degenerate line pp.
      have B := (card_filter_add_card_filter_not (s := s) (· ∈ L)).trans hs
      rw [F] at B
      have J : #{z ∈ s | z ∉ L} = 2 := Nat.add_left_cancel (n := 5) B
      obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #{z ∈ s | z ∉ L} by rw [J]; decide)
      obtain ⟨ps, pL⟩ := mem_filter.1 hp
      let R a := line[ℝ, p, a]
      have K {a z} (ha : a ∈ L) (hz : z ∈ L) (h : z ∈ R a) : z = a :=
        of_not_not fun n => pL (affineSpan_pair_le_of_mem_of_mem hz ha
          (affineSpan_pair_eq_of_left_mem_of_ne h n ▸ left_mem_affineSpan_pair ..))
      -- Every nonordinary pencil line contains another point outside L.
      have := (card_le_card_of_injOn (s := {z ∈ s | z ∈ L})
        (t := {z ∈ s | z ∉ L}.image R ∪ ordinaryLines s) R
        (fun a ha => mem_union.2 <| or_iff_not_imp_left.2 fun Q => by
          obtain ⟨as, aL⟩ := mem_filter.1 ha
          have m : p ≠ a := fun e => pL (e ▸ aL)
          refine mem_ordinaryLines.2 ⟨⟨p, ps, a, as, m, rfl⟩, card_eq_two.2 ⟨p, a, m, ?_⟩⟩
          ext z
          have := K (z := z) aL
          simp [R] at Q this ⊢
          exact ⟨fun ⟨sz, zl⟩ => if f : z ∈ L then .inr (this f zl) else
            .inl (of_not_not fun d => Q z sz f (affineSpan_pair_eq_of_right_mem_of_ne zl d)),
            by rintro (rfl | rfl) <;> simp [*, left_mem_affineSpan_pair, right_mem_affineSpan_pair]⟩)
        fun a ha b hb e => K (mem_filter.1 hb).2 (mem_filter.1 ha).2
          (e.le (right_mem_affineSpan_pair ..))).trans (card_union_le ..)
      have := card_image_le (s := {z ∈ s | z ∉ L}) (f := R)
      lia
    rw [sum_add_distrib, ← card_eq_sum_card_image, offDiag_card, hs, ← card_filter, ← o] at d
    lia
