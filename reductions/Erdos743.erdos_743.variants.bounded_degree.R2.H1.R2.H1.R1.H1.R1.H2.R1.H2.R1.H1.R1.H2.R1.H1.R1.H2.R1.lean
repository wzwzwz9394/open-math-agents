import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

private theorem packStars {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset ℕ}
    {T : (k : ℕ) → SimpleGraph (Fin k)}
    (free : (k : S) → Finset (Fin k.val))
    (fixed : (k : S) → Fin k.val → Fin n)
    (center : (Σ k : S, {v // v ∈ free k}) → Fin n) (tips : (Σ k : S, {v // v ∈ free k}) → Finset (Fin n)) (eligible : (Σ k : S, {v // v ∈ free k}) → Finset (Σ k : S, {v // v ∈ free k}))
    (crosses : ∀ (k : S) {u v}, (T k.val).Adj u v → (u ∈ free k ↔ v ∉ free k))
    (fixed_inj : ∀ k, Set.InjOn (fixed k) {v | v ∉ free k})
    (in_host : ∀ t x, x ∈ tips t → G.Adj (center t) x)
    (star_disj : ∀ t t' x x', x ∈ tips t → x' ∈ tips t' →
      s(center t, x) = s(center t', x') → t = t')
    (tips_eq : ∀ j t, t ∈ eligible j →
      tips t = ((T j.1.val).neighborFinset j.2.val).image (fixed j.1))
    (avoid_fixed : ∀ j t, t ∈ eligible j → ∀ v, v ∉ free j.1 → center t ≠ fixed j.1 v)
    (avoid_other : ∀ (k : S) (u v : {v // v ∈ free k}) (t t' : Σ k : S, {v // v ∈ free k}),
      u ≠ v → t ∈ eligible ⟨k, u⟩ → t' ∈ eligible ⟨k, v⟩ →
      center t ≠ center t')
    (pick : (Σ k : S, {v // v ∈ free k}) → (Σ k : S, {v // v ∈ free k})) (hi : Function.Injective pick) (hp : ∀ j, pick j ∈ eligible j) :
    ∃ f : (k : S) → Fin k.val → Fin n,
      (∀ k, Function.Injective (f k)) ∧
      (∀ k l : S, k ≠ l → Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      (⨆ k : S, (T k).map (f k)) ≤ G := by
  let f (k : S) (v : Fin k.val) : Fin n :=
    if hv : v ∈ free k then center (pick ⟨k, v, hv⟩) else fixed k v
  have f_free (k : S) (v : {v // v ∈ free k}) :
      f k v.val = center (pick ⟨k, v⟩) := dif_pos v.prop
  have f_fixed (k : S) {v : Fin k.val} (hv : v ∉ free k) :
      f k v = fixed k v := dif_neg hv
  have hfi (k : S) : Function.Injective (f k) := by
    intro u v h
    by_cases hu : u ∈ free k <;> by_cases hv : v ∈ free k
    · rw [f_free k ⟨u, hu⟩, f_free k ⟨v, hv⟩] at h
      by_contra hne
      exact avoid_other k ⟨u, hu⟩ ⟨v, hv⟩ _ _
        (fun e => hne (congrArg Subtype.val e)) (hp ⟨k, u, hu⟩) (hp ⟨k, v, hv⟩) h
    · rw [f_free k ⟨u, hu⟩, f_fixed k hv] at h
      exact (avoid_fixed ⟨k, u, hu⟩ _ (hp ⟨k, u, hu⟩) v hv h).elim
    · rw [f_fixed k hu, f_free k ⟨v, hv⟩] at h
      exact (avoid_fixed ⟨k, v, hv⟩ _ (hp ⟨k, v, hv⟩) u hu h.symm).elim
    · exact fixed_inj k hu hv (by simpa only [f_fixed k hu, f_fixed k hv] using h)
  have orient (k : S) {u v : Fin k.val} (h : (T k).Adj u v) (hu : u ∈ free k) :
      ∃ j : Σ k : S, {v // v ∈ free k}, j.1 = k ∧
        ∃ x ∈ tips (pick j), s(f k u, f k v) = s(center (pick j), x) := by
    let j : Σ k : S, {v // v ∈ free k} := ⟨k, u, hu⟩
    have hx : fixed k v ∈ tips (pick j) := by
      rw [tips_eq j _ (hp j)]
      exact mem_image.mpr ⟨v, (mem_neighborFinset _ _ _).mpr h, rfl⟩
    refine ⟨j, rfl, fixed k v, hx, ?_⟩
    rw [f_free k ⟨u, hu⟩, f_fixed k ((crosses k h).mp hu)]
  have classify (k : S) {u v : Fin n} (h : ((T k).map (f k)).Adj u v) :
      ∃ j : Σ k : S, {v // v ∈ free k}, j.1 = k ∧
        ∃ x ∈ tips (pick j), s(u, v) = s(center (pick j), x) := by
    obtain ⟨_, a, b, hab, rfl, rfl⟩ := h
    by_cases ha : a ∈ free k
    · exact orient k hab ha
    · rw [Sym2.eq_swap (a := f k a) (b := f k b)]
      exact orient k hab.symm ((crosses k hab.symm).mpr ha)
  refine ⟨f, hfi, ?_, ?_⟩
  · intro k l hne
    rw [Set.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro hk hl
      obtain ⟨j, hj, x, hx, he⟩ := classify k ((mem_edgeSet _).mp hk)
      obtain ⟨i, hi', y, hy, he'⟩ := classify l ((mem_edgeSet _).mp hl)
      have hji := hi (star_disj _ _ _ _ hx hy (he.symm.trans he'))
      exact hne (hj.symm.trans ((congrArg Sigma.fst hji).trans hi'))
  · apply iSup_le
    intro k u v h
    obtain ⟨j, _, x, hx, he⟩ := classify k h
    apply (mem_edgeSet G).mp
    rw [he]
    exact (mem_edgeSet G).mpr (in_host _ x hx)

/-- Embed the fixed side and allocate host stars with a fractional assignment. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
      S ⊆ Icc ((n + 7) / 8) (n - n / (10000 * d)) →
      59 * n / 100 ≤ (S ∩ Icc ((n + 7) / 8) (7 * n / 8)).card →
      (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
      ∑ k ∈ S, (k - 1) = G.edgeFinset.card →
      ∀ a : ℝ, (9 / 10 : ℝ) ≤ a → a ≤ 39 / 40 →
        (∀ v, a * n - (331 / 10000 : ℝ) * n ≤ (G.degree v : ℝ) ∧
          (G.degree v : ℝ) ≤ a * n + (102 / 10000 : ℝ) * n) →
        (∀ u v : Fin n, u ≠ v →
          let c : ℝ := (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
          a ^ 2 * n - (351 / 5000 : ℝ) * n ≤ c ∧
            c ≤ a ^ 2 * n + (122 / 5000 : ℝ) * n) →
        ∃ (free : (k : S) → Finset (Fin k.val)) (fixed : (k : S) → Fin k.val → Fin n),
          let J := Σ k : S, {v // v ∈ free k}
          ∃ (center : J → Fin n) (tips : J → Finset (Fin n)) (eligible : J → Finset J)
            (mass : J → J → ℚ),
            (∀ (k : S) {u v}, (T k.val).Adj u v → (u ∈ free k ↔ v ∉ free k)) ∧
            (∀ k, Set.InjOn (fixed k) {v | v ∉ free k}) ∧
            (∀ t x, x ∈ tips t → G.Adj (center t) x) ∧
            (∀ t t' x x', x ∈ tips t → x' ∈ tips t' → s(center t, x) = s(center t', x') → t = t') ∧
            (∀ j t, t ∈ eligible j →
              tips t = ((T j.1.val).neighborFinset j.2.val).image (fixed j.1)) ∧
            (∀ j t, t ∈ eligible j → ∀ v, v ∉ free j.1 → center t ≠ fixed j.1 v) ∧
            (∀ (k : S) (u v : {v // v ∈ free k}) (t t' : J),
              u ≠ v → t ∈ eligible ⟨k, u⟩ → t' ∈ eligible ⟨k, v⟩ → center t ≠ center t') ∧
            (∀ j t, 0 ≤ mass j t) ∧
            (∀ j t, t ∉ eligible j → mass j t = 0) ∧
            (∀ j, ∑ t, mass j t = 1) ∧ (∀ t, ∑ j, mass j t ≤ 1)

/-- Round the fractional assignment to an injection by the finite Hall theorem. -/
def H2 : Prop :=
  ∀ (J E : Type) [Fintype J] [Fintype E]
    (L : J → Finset E) (w : J → E → ℚ),
    (∀ j e, 0 ≤ w j e) →
    (∀ j e, e ∉ L j → w j e = 0) →
    (∀ j, ∑ e : E, w j e = 1) →
    (∀ e, ∑ j : J, w j e ≤ 1) →
    ∃ f : J → E, Function.Injective f ∧ ∀ j, f j ∈ L j

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d hd
  obtain ⟨N, hN⟩ := h1 d hd
  refine ⟨max N 1, ?_⟩
  intro n hn G S T hS hband hT hsum a ha hA hdeg hcod
  obtain ⟨free, fixed, center, tips, eligible, mass, crosses, fixed_inj, in_host,
    star_disj, tips_eq, avoid_fixed, avoid_other, hnonneg, hsupport, hrow, hcol⟩ :=
      hN n ((le_max_left _ _).trans hn) G S T hS hband hT hsum a ha hA hdeg hcod
  obtain ⟨pick, hpick, hmenu⟩ := h2 _ _ eligible mass hnonneg hsupport hrow hcol
  obtain ⟨p, hp, hdj, hG⟩ := packStars (T := T) free fixed center tips eligible
    crosses fixed_inj in_host star_disj tips_eq avoid_fixed avoid_other pick hpick hmenu
  have hn' : 0 < n := (le_max_right _ _).trans hn
  let f (k : ℕ) (v : Fin k) : Fin n := if hk : k ∈ S then p ⟨k, hk⟩ v else ⟨0, hn'⟩
  have hf (k : S) : f k.val = p k := by
    funext v
    exact dif_pos k.prop
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k hk
    rw [hf ⟨k, hk⟩]
    exact hp ⟨k, hk⟩
  · intro k hk l hl hne
    rw [hf ⟨k, hk⟩, hf ⟨l, hl⟩]
    exact hdj ⟨k, hk⟩ ⟨l, hl⟩ (fun e => hne (congrArg Subtype.val e))
  · have heq : (⨆ k : S, (T k).map (f k)) = ⨆ k : S, (T k).map (p k) :=
      iSup_congr fun k => congrArg (fun g => (T k).map g) (hf k)
    exact heq.symm ▸ hG

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
