import FormalConjectures.ErdosProblems.«743»

-- Problem: Erdős Problem 743 — stars or paths (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/743.lean:115 (declaration Erdos743.erdos_743.variants.stars_or_paths)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (previous record: PR #38891)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ff74a4e1fb82e9aadad84ccc10138b4e142bf6d/proofs/Erdos743.erdos_743.variants.stars_or_paths.lean (via LTS Wiki)
-- Source: https://users.renyi.hu/~gyarfas/Cikkek/10_GyarfasLehel_PackingTreesOfDifferentOrderIntoKn.pdf (Theorem 2)

/-!
Use the preceding proof's star and zigzag embeddings, but place each order
independently. The only parameter needed is how many larger stars of the
same parity there are. Two placements of that parity are separated either
by the larger star's center or by the two diagonals of the larger path.
Reversing the odd-order placements separates the two parity classes.
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.stars_or_paths := by
  intro n T hT
  classical
  let P (k : ℕ) := ∃ c : Fin k, T k = starGraph c
  let S (k : ℕ) := (Ioc (k / 2) ((n - k % 2) / 2)).filter fun i => P (2 * i + k % 2)
  let s (k : ℕ) := (S k).card
  let φ (k : ℕ) : Equiv.Perm (Fin n) := if k % 2 = 0 then 1 else Fin.revPerm
  have B (k : ℕ) (h : k ≤ n) : 2 * s k + k ≤ n := by
    have H : s k ≤ ((n - k % 2) / 2) - k / 2 := by
      rw [← Nat.card_Ioc]
      exact card_le_card (filter_subset ..)
    omega
  have pack (k : Set.Icc 2 n) : ∃ f : Fin k.val → Fin n, Function.Injective f ∧
      ∀ u v, ((T k).map f).Adj u v →
        let x : ℕ := φ k u
        let y : ℕ := φ k v
        s k ≤ x ∧ s k ≤ y ∧ x + y < 2 * s k + k.val ∧
        (if P k then x = s k ∨ y = s k else 2 * s k + k.val ≤ x + y + 2) := by
    obtain ⟨k, hk, hn⟩ := k
    dsimp only
    have H := B k hn
    by_cases h : P k
    · obtain ⟨c, hc⟩ := h
      let : NeZero k := ⟨by omega⟩
      refine ⟨fun x => (φ k).symm ⟨s k + Equiv.swap c 0 x, by omega⟩,
        fun x y e => (Equiv.swap c 0).injective (Fin.ext (by simpa using e)), ?_⟩
      have hp : P k := ⟨c, hc⟩
      rintro _ _ ⟨-, a, b, e, rfl, rfl⟩
      simp [hc] at e
      rcases e with ⟨_, rfl | rfl⟩ <;> simp [hp] <;> omega
    · obtain ⟨e⟩ := (hT k ⟨hk,hn⟩).2.resolve_left h
      refine ⟨fun x => (φ k).symm ⟨s k + if (e x : ℕ) % 2 = 0 then k - 1 - e x / 2 else e x / 2,
        by split_ifs <;> omega⟩, fun x y q => e.injective (Fin.ext ?_), ?_⟩
      · simp at q
        split_ifs at q <;> omega
      rintro _ _ ⟨-, a, b, q, rfl, rfl⟩
      have := pathGraph_adj.1 (e.map_adj_iff.2 q)
      simp [h]
      split_ifs <;> omega
  choose f i H using pack
  refine ⟨f, i, fun ⟨k, hk, kn⟩ ⟨l, hl, ln⟩ hkl =>
    SimpleGraph.disjoint_edgeSet.2 (SimpleGraph.disjoint_left.2 fun u v a b => ?_)⟩
  have A := H _ u v a
  have D := H _ u v b
  dsimp only at A D hkl
  by_cases e : k % 2 = l % 2
  · have E : φ k = φ l := by simp [φ, e]
    rw [E] at A
    by_cases p : P l
    · have lt : s l < s k := by
        apply card_lt_card
        refine ⟨fun x h => ?_, fun h => ?_⟩
        · simp only [S, mem_filter, mem_Ioc, e] at h ⊢
          exact ⟨by omega, h.2⟩
        have m := @h (l / 2) (by simp [S, e, show 2 * (l / 2) + l % 2 = l by omega, p]; omega)
        simp [S] at m
      rw [if_pos p] at D
      omega
    · have le : s k ≤ s l + (l / 2 - k / 2 - 1) := by
        rw [← Nat.card_Ioo]
        refine (card_le_card ?_).trans (card_union_le ..)
        intro x h
        simp only [S, mem_filter, mem_Ioc, mem_union, mem_Ioo, e] at h ⊢
        have : x ≠ l / 2 := fun q => p (by simpa [show 2 * x + l % 2 = l by omega] using h.2)
        exact if c : l / 2 < x then .inl ⟨⟨c, h.1.2⟩, h.2⟩ else .inr (by omega)
      rw [if_neg p] at D
      omega
  have := B k kn
  have := B l ln
  simp only [φ] at A D
  split_ifs at A D <;> simp [Fin.revPerm_apply, Fin.val_rev] at A D <;> omega
