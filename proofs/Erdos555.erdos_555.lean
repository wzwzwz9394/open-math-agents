import FormalConjectures.ErdosProblems.«555»

/-!
# 偶圈 Ramsey 数的有限容斥公式

令 A(t) 为删去边集 t 后不含指定偶圈的生成子图数，允许孤立顶点。
对 t 求和，交错项为 (-1)^|t| A(t)^k。所得整数计算有序覆盖数，
覆盖中的同一条边可以出现多次。每条边保留一种颜色即可得到染色。
最后计算这个整数为正的项数。求和上界来自对单色星的两次抽屉原理。
-/

open Finset

namespace CycleCover

/-- Represent each edge once, in increasing order. -/
def edge {m : ℕ} (a b : Fin m) := (min a b, max a b)

def edges (m : ℕ) : Finset (Fin m × Fin m) := univ.filter fun e => e.1 < e.2

def step {v : ℕ} (i : Fin v) : Fin v :=
  ⟨(i.val + 1) % v, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)⟩

/-- The single-colour graphs. All tests here are finite and independent of k. -/
def graphs (m n : ℕ) : Finset (Finset (Fin m × Fin m)) :=
  (edges m).powerset.filter fun g =>
    ∀ p : Fin (2*n) → Fin m, (∀ i j, p i = p j → i = j) →
      ¬ ∀ i, edge (p i) (p (step i)) ∈ g

abbrev Graph (m n : ℕ) := ↥(graphs m n)

def avoiding (m n : ℕ) (t : Finset (Fin m × Fin m)) : Finset (Graph m n) :=
  univ.filter fun g => ∀ e ∈ t, e ∉ g.val

/-- Inclusion-exclusion over absent edges. Only the exponent involves k. -/
def polynomial (m n k : ℕ) : ℤ :=
  ∑ t ∈ (edges m).powerset, (-1 : ℤ) ^ t.card * ((avoiding m n t).card : ℤ) ^ k

def bound (k n : ℕ) : ℕ :=
  let a := k * (n-1) + 1
  a + (k * a.choose n * (n-1) + 1)

def missed (m n k : ℕ) (e : Fin m × Fin m) : Finset (Fin k → Graph m n) :=
  univ.filter fun f => ∀ c, e ∉ (f c).val

theorem positive_iff (m n k : ℕ) :
    0 < polynomial m n k ↔
      ∃ f : Fin k → Graph m n, ∀ e ∈ edges m, ∃ c, e ∈ (f c).val := by
  have h (t : Finset (Fin m × Fin m)) :
      t.inf (missed m n k) = Fintype.piFinset (fun _ : Fin k => avoiding m n t) := by
    ext f
    simp only [Finset.mem_inf, missed, mem_filter, mem_univ, true_and,
      Fintype.mem_piFinset, avoiding]
    exact ⟨fun h c e he => h e he c, fun h e he c => h c e he⟩
  have heq := Finset.inclusion_exclusion_card_inf_compl (edges m) (missed m n k)
  simp only [h, Fintype.card_piFinset_const, Nat.cast_pow] at heq
  unfold polynomial
  rw [← heq, Int.natCast_pos, Finset.card_pos]
  simp [Finset.Nonempty, Finset.mem_inf, missed]

end CycleCover

open CycleCover

def OMA.answer : ℕ → ℕ → ℕ := fun k n =>
  ∑ m ∈ range (bound k n), if 0 < polynomial m n k then 1 else 0

namespace CycleCover

variable {m n k : ℕ}

theorem edge_comm (a b : Fin m) : edge a b = edge b a := by
  simp only [edge, min_comm a b, max_comm a b]

theorem mem_edges {a b : Fin m} (h : a ≠ b) : edge a b ∈ edges m := by
  rcases lt_or_gt_of_ne h with h | h
  · simpa [edges, edge, min_eq_left h.le, max_eq_right h.le] using h
  · simpa [edges, edge, min_eq_right h.le, max_eq_left h.le] using h

theorem step_parity (i : Fin (2*n)) : i.val % 2 ≠ (step i).val % 2 := by
  change i.val % 2 ≠ ((i.val + 1) % (2*n)) % 2
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  omega

theorem cycle_iff (χ : Erdos555.EdgeColoring m k) :
    Erdos555.ContainsMonochromaticCopy (Erdos555.EvenCycleAdj n) χ ↔
      ∃ p : Fin (2*n) → Fin m, Function.Injective p ∧
        ∃ c, ∀ i, χ.color (p i) (p (step i)) = c := by
  constructor
  · rintro ⟨p, hp, c, hc⟩
    exact ⟨p, hp, c, fun i => hc i (step i) (Or.inl rfl)⟩
  · rintro ⟨p, hp, c, hc⟩
    refine ⟨p, hp, c, fun a b hab => ?_⟩
    rcases hab with hab | hab
    · have he : step a = b := Fin.ext hab
      rw [← he]
      exact hc a
    · have he : step b = a := Fin.ext hab
      rw [← he, χ.symm]
      exact hc b

def forced (k n m : ℕ) : Prop :=
  ∀ χ : Erdos555.EdgeColoring m k,
    Erdos555.ContainsMonochromaticCopy (Erdos555.EvenCycleAdj n) χ

theorem cover_iff (hk : 1 ≤ k) :
    0 < polynomial m n k ↔ ¬ forced k n m := by
  rw [positive_iff]
  constructor
  · rintro ⟨f, hf⟩ hall
    have hex (e : ↥(edges m)) : ∃ c, e.val ∈ (f c).val := hf _ e.property
    choose pick hpick using hex
    let col (e : Fin m × Fin m) : Fin k := if he : e ∈ edges m then pick ⟨e, he⟩ else ⟨0, hk⟩
    have hcol (e : Fin m × Fin m) (he : e ∈ edges m) : e ∈ (f (col e)).val := by
      simp only [col, dif_pos he]
      exact hpick ⟨e, he⟩
    let χ : Erdos555.EdgeColoring m k :=
      ⟨fun a b => col (edge a b), fun a b => congrArg col (edge_comm a b)⟩
    obtain ⟨p, hp, c, hc⟩ := (cycle_iff χ).mp (hall χ)
    apply (mem_filter.mp (f c).property).2 p (fun _ _ => @hp _ _)
    intro i
    have hi : i ≠ step i := fun h => step_parity i (congrArg (fun j => j.val % 2) h)
    have hg := hcol _ (mem_edges (hp.ne hi))
    have hc' : col (edge (p i) (p (step i))) = c := hc i
    rw [hc'] at hg
    exact hg
  · intro h
    unfold forced at h
    push Not at h
    obtain ⟨χ, hχ⟩ := h
    let g (c : Fin k) := (edges m).filter fun e => χ.color e.1 e.2 = c
    have hg (c : Fin k) : g c ∈ graphs m n := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
      intro p hp hem
      apply hχ
      refine (cycle_iff χ).mpr ⟨p, fun {_ _} => hp _ _, c, fun i => ?_⟩
      have hi := (mem_filter.mp (hem i)).2
      rcases le_total (p i) (p (step i)) with hle | hle
      · simpa only [edge, min_eq_left hle, max_eq_right hle] using hi
      · rw [χ.symm]
        simpa only [edge, min_eq_right hle, max_eq_left hle] using hi
    exact ⟨fun c => ⟨g c, hg c⟩, fun e he => ⟨χ.color e.1 e.2, mem_filter.mpr ⟨he, rfl⟩⟩⟩

theorem forced_mono {l : ℕ} (h : forced k n m) (hle : m ≤ l) : forced k n l := by
  intro χ
  let j := Fin.castLEEmb hle
  obtain ⟨p, hp, c, hc⟩ := h ⟨fun a b => χ.color (j a) (j b), fun _ _ => χ.symm _ _⟩
  exact ⟨j ∘ p, j.injective.comp hp, c, hc⟩

/-- 每个右侧顶点可以选出一颗带颜色的 n 星。 -/
theorem star {a : ℕ} (f : Fin a → Fin k) (h : k * (n-1) < a) :
    ∃ z : Fin k × {s : Finset (Fin a) // s.card = n}, ∀ i ∈ z.2.val, f i = z.1 := by
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := n-1)
    (by simpa using h)
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq (le_trans
    (show n ≤ n-1+1 by omega) hc)
  exact ⟨(c, ⟨s, hsize⟩), fun i hi => (mem_filter.mp (hs hi)).2⟩

/-- n 个右侧顶点选到相同的星，给出单色完全二部图。 -/
theorem rectangle {a b : ℕ} (f : Fin a → Fin b → Fin k)
    (ha : k * (n-1) < a) (hb : k * a.choose n * (n-1) < b) :
    ∃ (l : Fin n ↪ Fin a) (r : Fin n ↪ Fin b) (c : Fin k), ∀ i j, f (l i) (r j) = c := by
  choose z hz using fun j => star (fun i => f i j) ha
  obtain ⟨w, hw⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card z (n := n-1)
    (by simpa [Fintype.card_prod] using hb)
  obtain ⟨l, hl⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin n) (s := w.2.val) (by rw [Fintype.card_fin, w.2.property])
  obtain ⟨r, hr⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin n)
    (le_trans (show Fintype.card (Fin n) ≤ n-1+1 by rw [Fintype.card_fin]; omega) hw)
  refine ⟨l, r, w.1, fun i j => ?_⟩
  have hj : z (r j) = w := (mem_filter.mp (hr (Set.mem_range_self j))).2
  have ht := hz (r j)
  rw [hj] at ht
  exact ht _ (hl (Set.mem_range_self i))

def half (i : Fin (2*n)) : Fin n := ⟨i.val / 2, by omega⟩

theorem from_rectangle (χ : Erdos555.EdgeColoring m k) (l r : Fin n ↪ Fin m)
    (sep : ∀ i j, l i ≠ r j) (c : Fin k) (hc : ∀ i j, χ.color (l i) (r j) = c) :
    Erdos555.ContainsMonochromaticCopy (Erdos555.EvenCycleAdj n) χ := by
  let p (i : Fin (2*n)) := if i.val % 2 = 0 then l (half i) else r (half i)
  refine (cycle_iff χ).mpr ⟨p, ?_, c, ?_⟩
  · intro i j hij
    unfold p at hij
    split_ifs at hij with hi hj hj
    · have he : i.val / 2 = j.val / 2 := congrArg Fin.val (l.injective hij)
      exact Fin.ext (by omega)
    · exact (sep _ _ hij).elim
    · exact (sep _ _ hij.symm).elim
    · have he : i.val / 2 = j.val / 2 := congrArg Fin.val (r.injective hij)
      exact Fin.ext (by omega)
  · intro i
    have h := step_parity i
    unfold p
    split_ifs with hi hj hj
    · omega
    · exact hc _ _
    · rw [χ.symm]
      exact hc _ _
    · omega

theorem forced_bound (k n : ℕ) : forced k n (bound k n) := by
  intro χ
  let a := k * (n-1) + 1
  let b := k * a.choose n * (n-1) + 1
  let L : Fin a ↪ Fin (bound k n) := Fin.castAddEmb b
  let R : Fin b ↪ Fin (bound k n) := Fin.natAddEmb a
  obtain ⟨l, r, c, hc⟩ := rectangle (n := n) (fun i j => χ.color (L i) (R j))
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  refine from_rectangle χ (l.trans L) (r.trans R) ?_ c hc
  intro i j he
  have hv : (l i).val = a + (r j).val := congrArg Fin.val he
  have := (l i).isLt
  omega

/-- 正项对应于尚可避免单色偶圈的阶数，构成从零开始的初始段。 -/
theorem least (hk : 1 ≤ k) (n : ℕ) :
    IsLeast {m | forced k n m} (OMA.answer k n) := by
  let s := (range (bound k n)).filter fun m => 0 < polynomial m n k
  have ha : OMA.answer k n = s.card := by
    simp only [OMA.answer, Finset.sum_boole, Nat.cast_id, s]
  rw [ha]
  have upper (m : ℕ) (hm : forced k n m) : s.card ≤ m := by
    have hsub : s ⊆ range m := by
      intro i hi
      apply mem_range.mpr
      exact lt_of_not_ge fun hle => (cover_iff hk).mp (mem_filter.mp hi).2 (forced_mono hm hle)
    simpa only [card_range] using card_le_card hsub
  refine ⟨?_, fun m hm => upper m hm⟩
  change forced k n s.card
  by_contra h
  have hb : s.card < bound k n :=
    lt_of_not_ge fun hle => h (forced_mono (forced_bound k n) hle)
  have hsub : range (s.card + 1) ⊆ s := by
    intro i hi
    have hle : i ≤ s.card := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hb),
      (cover_iff hk).mpr fun hi' => h (forced_mono hi' hle)⟩
  have hc := card_le_card hsub
  rw [card_range] at hc
  exact Nat.not_succ_le_self _ hc

end CycleCover

theorem OMA.solution : Erdos555.erdos_555.answer = OMA.answer → type_of% @Erdos555.erdos_555 := by
  intro h
  rw [h]
  intro k n hk hn
  exact ⟨hn, CycleCover.least hk n⟩
