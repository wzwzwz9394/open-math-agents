import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1` (`CycleBounds`)

Self-contained kernel-verified proofs of all three universal cycle bounds for all `m >= 5`:
1. Single-cycle 1-shift internal chord bound `e(B[C])` for all `d >= 1`.
2. Linear/cyclic `{2, ..., d + 1}`-free subset cardinality bound `<= 2*(L/(d+3)) + min 2 (L%(d+3))`.
3. 2-Row Universal Cross-Cycle Bound `e(C_1, C_2) <= L_2 * alpha(L_1; {2..d_1+1}) + 3*(L_1 + L_2)`
   for ALL `1 <= d_1 <= d_2` (including `d_2 >= 8`).
-/

section
open SimpleGraph Finset
open scoped Classical

namespace Erdos556EvenH4H4H1

/-! ### Part 1: Alternating Cycle Builder -/

private lemma cycleGraph_adj_iff_aux {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ (a - b = 1 ∨ b - a = 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro (h | h)
    · left; exact Fin.ext (by rw [h, h1])
    · right; exact Fin.ext (by rw [h, h1])
  · rintro (h | h)
    · left; rw [h, h1]
    · right; rw [h, h1]

private lemma cycle_of_alt {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (u v : Fin k → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (hdisj : ∀ i j : Fin k, u i ≠ v j)
    (h1 : ∀ i : Fin k, G.Adj (u i) (v i))
    (h2 : ∀ i : Fin k, G.Adj (v i) (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → V := fun t =>
    if t.val % 2 = 0 then u ⟨t.val / 2, by omega⟩ else v ⟨t.val / 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab; dsimp only [f] at hab
    split_ifs at hab with ha hb hb'
    · exact Fin.ext (by have := Fin.mk.inj (hu hab); omega)
    · exact absurd hab (hdisj _ _)
    · exact absurd hab.symm (hdisj _ _)
    · exact Fin.ext (by have := Fin.mk.inj (hv hab); omega)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  have hstep : ∀ a b : Fin (2 * k), b - a = 1 → G.Adj (f a) (f b) := by
    intro a b hba
    have ha := a.isLt; have hb := b.isLt
    have hbval : b.val = (a.val + 1) % (2 * k) := by
      have h1' : b = a + 1 := eq_add_of_sub_eq' hba
      rw [h1', Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    dsimp only [f]
    by_cases hae : a.val % 2 = 0
    · have hbo : b.val % 2 = 1 := by
        rw [hbval]
        by_cases hlt : a.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · omega
      have hdiv : b.val / 2 = a.val / 2 := by
        rw [hbval, Nat.mod_eq_of_lt (by omega)]; omega
      rw [if_pos hae, if_neg (by omega)]
      have heq : (⟨b.val / 2, by omega⟩ : Fin k) = ⟨a.val / 2, by omega⟩ := Fin.ext hdiv
      rw [heq]; exact h1 ⟨a.val / 2, by omega⟩
    · have hbe : b.val % 2 = 0 := by
        rw [hbval]
        by_cases hlt : a.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : a.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
      have hdiv : b.val / 2 = (a.val / 2 + 1) % k := by
        rw [hbval]
        by_cases hlt : a.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have : a.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]; simp
          have : a.val / 2 + 1 = k := by omega
          rw [this, Nat.mod_self]
      rw [if_neg hae, if_pos hbe]
      have heq : (⟨b.val / 2, by omega⟩ : Fin k) = ⟨(a.val / 2 + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hdiv
      rw [heq]; exact h2 ⟨a.val / 2, by omega⟩
  intro a b hab
  rcases (cycleGraph_adj_iff_aux (by omega : 3 ≤ 2 * k) a b).mp hab with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

/-! ### Part 2: Linear & Cyclic `{2, ..., d + 1}`-Free Subset Bound -/

/-- Any subset `S ⊆ [a, a + s)` of length `s <= d + 3` avoiding linear differences in `{2..d+1}`
has cardinality at most `min 2 s`. -/
private lemma block_forb_card_le {d a s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d + 3)
    (S : Finset ℕ) (hsub : ∀ x ∈ S, a ≤ x ∧ x < a + s)
    (hforb : ∀ x ∈ S, ∀ y ∈ S, x < y → y - x < 2 ∨ d + 1 < y - x) :
    S.card ≤ min 2 s := by
  have hle_s : S.card ≤ s := by
    have h1 : S ⊆ Finset.Ico a (a + s) := fun x hx => Finset.mem_Ico.mpr (hsub x hx)
    exact le_trans (Finset.card_le_card h1) (by simp)
  have hle_2 : S.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
    set u := S.min' hne1
    have hu : u ∈ S := Finset.min'_mem S hne1
    have hne2 : (S.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
    set v := (S.erase u).min' hne2
    have hv_e : v ∈ S.erase u := Finset.min'_mem _ hne2
    have hv : v ∈ S := Finset.mem_of_mem_erase hv_e
    have huv : u < v := lt_of_le_of_ne (Finset.min'_le S v hv) (Finset.ne_of_mem_erase hv_e).symm
    have hne3 : ((S.erase u).erase v).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv_e, Finset.card_erase_of_mem hu]; omega)
    set w := ((S.erase u).erase v).min' hne3
    have hw_ee : w ∈ (S.erase u).erase v := Finset.min'_mem _ hne3
    have hw_e : w ∈ S.erase u := Finset.mem_of_mem_erase hw_ee
    have hw : w ∈ S := Finset.mem_of_mem_erase hw_e
    have hvw : v < w := lt_of_le_of_ne (Finset.min'_le _ w hw_e) (Finset.ne_of_mem_erase hw_ee).symm
    have huw : u < w := lt_trans huv hvw
    have hu_b := hsub u hu; have hw_b := hsub w hw
    have h1 := hforb u hu v hv huv
    have h2 := hforb v hv w hw hvw
    have h3 := hforb u hu w hw huw
    omega
  exact le_min hle_2 hle_s

/-- Linear `{2, ..., d + 1}`-free bound on `[lo, lo + L)`. -/
private lemma linear_forb_card_le {d lo L : ℕ} (hd : 1 ≤ d)
    (S : Finset ℕ) (hsub : ∀ x ∈ S, lo ≤ x ∧ x < lo + L)
    (hforb : ∀ x ∈ S, ∀ y ∈ S, x < y → y - x < 2 ∨ d + 1 < y - x) :
    S.card ≤ 2 * (L / (d + 3)) + min 2 (L % (d + 3)) := by
  set B := d + 3
  set q := L / B
  set r := L % B
  have hL : L = q * B + r := by rw [mul_comm]; exact (Nat.div_add_mod L B).symm
  have hr : r < B := Nat.mod_lt L (by omega)
  let blk : ℕ → Finset ℕ := fun j =>
    S.filter (fun x => lo + j * B ≤ x ∧ x < lo + min L ((j + 1) * B))
  have hcover : S ⊆ (Finset.range (q + 1)).biUnion blk := by
    intro x hx
    have hxb := hsub x hx
    have hjlt : (x - lo) / B < q + 1 := by
      have : (x - lo) / B ≤ L / B := Nat.div_le_div_right (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨(x - lo) / B, Finset.mem_range.mpr hjlt,
      Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
    · have := Nat.div_mul_le_self (x - lo) B; omega
    · have := Nat.lt_div_mul_add (a := x - lo) (b := B) (by omega : 0 < B)
      have hmul : ((x - lo) / B + 1) * B = (x - lo) / B * B + B := by ring
      omega
  have hsum : S.card ≤ ∑ j ∈ Finset.range (q + 1), (blk j).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hfull : ∀ j ∈ Finset.range q, (blk j).card ≤ 2 := by
    intro j hj; have hjq := Finset.mem_range.mp hj
    have hmin : min L ((j + 1) * B) = (j + 1) * B := by
      apply min_eq_right
      have h1 : (j + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
      omega
    have hle := block_forb_card_le hd (a := lo + j * B) (s := B) le_rfl (blk j)
      (fun x hx => by
        have h1 := (Finset.mem_filter.mp hx).2; rw [hmin] at h1
        have : (j + 1) * B = j * B + B := by ring
        omega)
      (fun x hx y hy hxy => hforb x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
    exact le_trans hle (min_le_left _ _)
  have htail : (blk q).card ≤ min 2 r := by
    have hmin : min L ((q + 1) * B) = q * B + r := by
      have : (q + 1) * B = q * B + B := by ring
      omega
    exact block_forb_card_le hd (a := lo + q * B) (s := r) (by omega) (blk q)
      (fun x hx => by
        have h1 := (Finset.mem_filter.mp hx).2; rw [hmin] at h1; omega)
      (fun x hx y hy hxy => hforb x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
  rw [Finset.sum_range_succ] at hsum
  have hqsum : ∑ j ∈ Finset.range q, (blk j).card ≤ 2 * q := by
    calc ∑ j ∈ Finset.range q, (blk j).card
        ≤ ∑ _j ∈ Finset.range q, 2 := Finset.sum_le_sum hfull
      _ = q * 2 := by simp
      _ = 2 * q := by ring
  omega

/-- Part (b): Cyclic `{2, ..., d + 1}`-free bound on `Fin L`. -/
theorem cyclic_forb_card_le (m d : ℕ) (hm : 5 ≤ m) (hd : 1 ≤ d)
    (S : Finset (Fin (m + d)))
    (hforb : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
      (⟨(x.val + t) % (m + d), Nat.mod_lt _ (by omega)⟩ : Fin (m + d)) ∉ S) :
    S.card ≤ 2 * ((m + d) / (d + 3)) + min 2 ((m + d) % (d + 3)) := by
  let S' : Finset ℕ := S.image Fin.val
  have hcard : S'.card = S.card := Finset.card_image_of_injective _ Fin.val_injective
  rw [← hcard]
  refine linear_forb_card_le hd (lo := 0) (L := m + d) S' ?_ ?_
  · intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨by omega, by simpa using a.isLt⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    by_contra hbad; push Not at hbad
    have hmod : (a.val + (b.val - a.val)) % (m + d) = b.val := by
      have : a.val + (b.val - a.val) = b.val := by omega
      rw [this, Nat.mod_eq_of_lt b.isLt]
    have heq : (⟨(a.val + (b.val - a.val)) % (m + d), Nat.mod_lt _ (by omega)⟩ : Fin (m + d)) = b :=
      Fin.ext hmod
    exact hforb a ha (b.val - a.val) hbad.1 hbad.2 (by rw [heq]; exact hb)

/-! ### Part 3: Universal 1-Shift Internal Chord Bound (`e(B[C])`) -/

/-- Part (a): For any shortest cycle `C_{2L}` (`L = m + d`, `m >= 5, d >= 1`) with no cycles of
length `2m, ..., 2(L - 1)`, `2 * e(B[C]) <= 4 * L + max(0, m - 2 - d) * L`. -/
theorem single_cycle_1shift_bound (m d : ℕ) (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin (m + d) ⊕ Fin (m + d)))
    (_hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hC1 : ∀ i : Fin (m + d), G.Adj (Sum.inl i) (Sum.inr i))
    (hC2 : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G)) :
    2 * (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) =>
      G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      if d ≤ m - 2 then 4 * (m + d) + (m - 2 - d) * (m + d) else 4 * (m + d) := by
  let L := m + d
  -- Helper: forbidden gaps `1 <= g <= d` give `C_{2(L - g)}`!
  have hno_small : ∀ (a : Fin L) (g : ℕ), 1 ≤ g → g ≤ d →
      ¬ G.Adj (Sum.inl a) (Sum.inr ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro a g hg1 hgd hadj
    set k := L - g
    have hk_ge : m ≤ k := by omega
    have hk_lt : k < L := by omega
    -- Cycle: u t = inl ((a + g + t) % L) for t >= 1, u 0 = inl a; v t = inr ((a + g + t) % L)!
    let u : Fin k → Fin L ⊕ Fin L := fun t =>
      if t.val = 0 then Sum.inl a
      else Sum.inl ⟨(a.val + g + t.val) % L, Nat.mod_lt _ (by omega)⟩
    let v : Fin k → Fin L ⊕ Fin L := fun t =>
      Sum.inr ⟨(a.val + g + t.val) % L, Nat.mod_lt _ (by omega)⟩
    have hmod_inj : ∀ s1 s2 : ℕ, s1 < L → s2 < L → (a.val + s1) % L = (a.val + s2) % L → s1 = s2 := by
      intro s1 s2 hs1 hs2 heq
      have h1 : (a.val + s1) % L = if a.val + s1 < L then a.val + s1 else a.val + s1 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have := a.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2 : (a.val + s2) % L = if a.val + s2 < L then a.val + s2 else a.val + s2 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have := a.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2] at heq; split_ifs at heq <;> omega
    refine hno k hk_ge hk_lt (cycle_of_alt (by omega) u v ?_ ?_ ?_ ?_ ?_)
    · intro x y hxy; dsimp only [u] at hxy; have hx := x.isLt; have hy := y.isLt
      split_ifs at hxy with hx0 hy0 hy0'
      · exact Fin.ext (by omega)
      · have hv := Fin.mk.inj (Sum.inl.inj hxy)
        have hv' : (a.val + 0) % L = (a.val + (g + y.val)) % L := by
          rw [add_zero, Nat.mod_eq_of_lt a.isLt, ← Nat.add_assoc]; exact hv
        have := hmod_inj 0 (g + y.val) (by omega) (by omega) hv'; omega
      · have hv := Fin.mk.inj (Sum.inl.inj hxy)
        have hv' : (a.val + (g + x.val)) % L = (a.val + 0) % L := by
          rw [add_zero, Nat.mod_eq_of_lt a.isLt, ← Nat.add_assoc]; exact hv
        have := hmod_inj (g + x.val) 0 (by omega) (by omega) hv'; omega
      · have hv := Fin.mk.inj (Sum.inl.inj hxy)
        rw [Nat.add_assoc, Nat.add_assoc] at hv
        have := hmod_inj (g + x.val) (g + y.val) (by omega) (by omega) hv; exact Fin.ext (by omega)
    · intro x y hxy; dsimp only [v] at hxy; have hx := x.isLt; have hy := y.isLt
      have hv := Fin.mk.inj (Sum.inr.inj hxy)
      rw [Nat.add_assoc, Nat.add_assoc] at hv
      have := hmod_inj (g + x.val) (g + y.val) (by omega) (by omega) hv; exact Fin.ext (by omega)
    · intro i j h; dsimp only [u, v] at h; split_ifs at h <;> cases h
    · intro i; dsimp only [u, v]
      split_ifs with hi0
      · convert hadj using 2; apply Fin.ext; dsimp; rw [hi0, add_zero]
      · exact hC1 _
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hlast : i.val + 1 = k
      · have hmod0 : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        rw [if_pos hmod0]
        have hstep := hC2 ⟨(a.val + g + i.val) % L, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((a.val + g + i.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a := by
          apply Fin.ext; dsimp
          rw [Nat.add_mod (_ % L) 1 L, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + g + i.val + 1 = a.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        rw [heq] at hstep; exact hstep
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [if_neg (by omega)]
        have hstep := hC2 ⟨(a.val + g + i.val) % L, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((a.val + g + i.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(a.val + g + (i.val + 1) % k) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp
          rw [hmod, Nat.add_mod (_ % L) 1 L, Nat.mod_mod, ← Nat.add_mod]; congr 1
        rw [heq] at hstep; exact hstep
  -- Helper: forbidden gaps `m - 1 <= g <= L - 2` give `C_{2(g + 1)}`!
  have hno_big : ∀ (a : Fin L) (g : ℕ), m - 1 ≤ g → g ≤ L - 2 →
      ¬ G.Adj (Sum.inl a) (Sum.inr ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro a g hgm hgl hadj
    set k := g + 1
    have hk_ge : m ≤ k := by omega
    have hk_lt : k < L := by omega
    let u : Fin k → Fin L ⊕ Fin L := fun t => Sum.inl ⟨(a.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    let v : Fin k → Fin L ⊕ Fin L := fun t => Sum.inr ⟨(a.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    have hmod_inj : ∀ s1 s2 : ℕ, s1 < L → s2 < L → (a.val + s1) % L = (a.val + s2) % L → s1 = s2 := by
      intro s1 s2 hs1 hs2 heq
      have h1 : (a.val + s1) % L = if a.val + s1 < L then a.val + s1 else a.val + s1 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have := a.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2 : (a.val + s2) % L = if a.val + s2 < L then a.val + s2 else a.val + s2 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have := a.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2] at heq; split_ifs at heq <;> omega
    refine hno k hk_ge hk_lt (cycle_of_alt (by omega) u v ?_ ?_ ?_ ?_ ?_)
    · intro x y hxy; have hv := Fin.mk.inj (Sum.inl.inj hxy)
      exact Fin.ext (hmod_inj x.val y.val (by have := x.isLt; omega) (by have := y.isLt; omega) hv)
    · intro x y hxy; have hv := Fin.mk.inj (Sum.inr.inj hxy)
      exact Fin.ext (hmod_inj x.val y.val (by have := x.isLt; omega) (by have := y.isLt; omega) hv)
    · intro i j h; cases h
    · intro i; exact hC1 _
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hlast : i.val + 1 = k
      · have hmod0 : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        convert hadj.symm using 2
        · apply Fin.ext; dsimp; congr 1; omega
        · apply Fin.ext; dsimp; rw [hmod0, add_zero, Nat.mod_eq_of_lt a.isLt]
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep := hC2 ⟨(a.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2
        apply Fin.ext; dsimp
        rw [hmod, Nat.add_mod (_ % L) 1 L, Nat.mod_mod, ← Nat.add_mod]; congr 1
  -- Helper: 1-shift exclusion for every gap `d + 1 <= g <= m - 2`: `a` and `(a + 1) % L` cannot BOTH have gap `g`!
  have h1shift : ∀ (a : Fin L) (g : ℕ), d + 1 ≤ g → g ≤ m - 2 →
      G.Adj (Sum.inl a) (Sum.inr ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩) →
      ¬ G.Adj (Sum.inl ⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
        (Sum.inr ⟨(a.val + 1 + g) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro a g hgd hgm h1 h2
    set k := L - 1
    let uIdx : Fin k → ℕ := fun t =>
      if t.val = 0 then 0
      else if t.val ≤ g then g + 1 - t.val
      else t.val + 1
    let vIdx : Fin k → ℕ := fun t =>
      if t.val < g then g - t.val
      else t.val + 1
    let u : Fin k → Fin L ⊕ Fin L := fun t => Sum.inl ⟨(a.val + uIdx t) % L, Nat.mod_lt _ (by omega)⟩
    let v : Fin k → Fin L ⊕ Fin L := fun t => Sum.inr ⟨(a.val + vIdx t) % L, Nat.mod_lt _ (by omega)⟩
    have hmod_inj : ∀ s1 s2 : ℕ, s1 < L → s2 < L → (a.val + s1) % L = (a.val + s2) % L → s1 = s2 := by
      intro s1 s2 hs1 hs2 heq
      have h1' : (a.val + s1) % L = if a.val + s1 < L then a.val + s1 else a.val + s1 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have := a.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2' : (a.val + s2) % L = if a.val + s2 < L then a.val + s2 else a.val + s2 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have := a.isLt; exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1', h2'] at heq; split_ifs at heq <;> omega
    refine hno k (by omega) (by omega) (cycle_of_alt (by omega) u v ?_ ?_ ?_ ?_ ?_)
    · intro x y hxy; have hv := Fin.mk.inj (Sum.inl.inj hxy)
      have hux : uIdx x < L := by dsimp [uIdx]; have := x.isLt; split_ifs <;> omega
      have huy : uIdx y < L := by dsimp [uIdx]; have := y.isLt; split_ifs <;> omega
      have he := hmod_inj _ _ hux huy hv
      dsimp [uIdx] at he; have := x.isLt; have := y.isLt
      split_ifs at he <;> exact Fin.ext (by omega)
    · intro x y hxy; have hv := Fin.mk.inj (Sum.inr.inj hxy)
      have hvx : vIdx x < L := by dsimp [vIdx]; have := x.isLt; split_ifs <;> omega
      have hvy : vIdx y < L := by dsimp [vIdx]; have := y.isLt; split_ifs <;> omega
      have he := hmod_inj _ _ hvx hvy hv
      dsimp [vIdx] at he; have := x.isLt; have := y.isLt
      split_ifs at he <;> exact Fin.ext (by omega)
    · intro i j h; cases h
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hi0 : i.val = 0
      · convert h1 using 2
        · apply Fin.ext; dsimp [uIdx]; rw [if_pos hi0, add_zero, Nat.mod_eq_of_lt a.isLt]
        · apply Fin.ext; dsimp [vIdx]; rw [if_pos (by omega), hi0, Nat.sub_zero]
      · by_cases hig : i.val < g
        · have hstep := hC2 ⟨(a.val + (g - i.val)) % L, Nat.mod_lt _ (by omega)⟩
          convert hstep.symm using 2
          · apply Fin.ext; dsimp [uIdx]; rw [if_neg hi0, if_pos (by omega)]
            rw [Nat.add_mod (_ % L) 1 L, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          · apply Fin.ext; dsimp [vIdx]; rw [if_pos hig]
        · by_cases higeq : i.val = g
          · convert h2 using 2
            · apply Fin.ext; dsimp [uIdx]; rw [if_neg hi0, if_pos (by omega)]; congr 1; omega
            · apply Fin.ext; dsimp [vIdx]; rw [if_neg hig]; congr 1; omega
          · convert hC1 ⟨(a.val + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ using 2
            · apply Fin.ext; dsimp [uIdx]; rw [if_neg hi0, if_neg (by omega)]
            · apply Fin.ext; dsimp [vIdx]; rw [if_neg hig]
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hlast : i.val + 1 = k
      · have hmod0 : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have hstep := hC2 ⟨(a.val + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2
        · apply Fin.ext; dsimp [vIdx]; rw [if_neg (by omega)]
        · apply Fin.ext; dsimp [uIdx]; rw [if_pos hmod0]
          rw [Nat.add_mod (_ % L) 1 L, Nat.mod_mod, ← Nat.add_mod]
          have : a.val + (i.val + 1) + 1 = a.val + L := by omega
          rw [this, Nat.add_mod_right, add_zero]
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hig : i.val < g
        · convert (hC1 ⟨(a.val + (g - i.val)) % L, Nat.mod_lt _ (by omega)⟩).symm using 2
          · apply Fin.ext; dsimp [vIdx]; rw [if_pos hig]
          · apply Fin.ext; dsimp [uIdx]; simp only [hmod]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
        · have hstep := hC2 ⟨(a.val + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
          convert hstep using 2
          · apply Fin.ext; dsimp [vIdx]; rw [if_neg hig]
          · apply Fin.ext; dsimp [uIdx]; simp only [hmod]; rw [if_neg (by omega), if_neg (by omega)]
            rw [Nat.add_mod (_ % L) 1 L, Nat.mod_mod, ← Nat.add_mod]; congr 1
  -- Partition edges by gap `g = (p.2.val + L - p.1.val) % L`!
  let E := Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let Eg : ℕ → Finset (Fin L × Fin L) := fun g =>
    E.filter fun p => (p.2.val + L - p.1.val) % L = g
  have hE_sum : E.card ≤ ∑ g ∈ Finset.range L, (Eg g).card := by
    have hsub : E ⊆ (Finset.range L).biUnion Eg := fun p hp =>
      Finset.mem_biUnion.mpr ⟨(p.2.val + L - p.1.val) % L,
        Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hEg_le_L : ∀ g, (Eg g).card ≤ L := fun g => by
    have h1 : (Eg g).card ≤ (Finset.univ : Finset (Fin L)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro p1 hp1 p2 hp2 hfst
      have hg1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have hg2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      have hp1lt := p1.1.isLt; have hp1r := p1.2.isLt; have hp2r := p2.2.isLt
      have hfeq : p1.1 = p2.1 := hfst
      rw [hfeq] at hg1
      have hmod1 : (p1.2.val + L - p2.1.val) % L = if p2.1.val ≤ p1.2.val then p1.2.val - p2.1.val else p1.2.val + L - p2.1.val := by
        split_ifs with hle
        · have : p1.2.val + L - p2.1.val = (p1.2.val - p2.1.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (p2.2.val + L - p2.1.val) % L = if p2.1.val ≤ p2.2.val then p2.2.val - p2.1.val else p2.2.val + L - p2.1.val := by
        split_ifs with hle
        · have : p2.2.val + L - p2.1.val = (p2.2.val - p2.1.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [← hg2] at hg1; rw [hmod1, hmod2] at hg1
      have hp2eq : p1.2 = p2.2 := Fin.ext (by split_ifs at hg1 <;> omega)
      exact Prod.ext hfeq hp2eq
    simpa using h1
  have hEg_zero : ∀ g, (1 ≤ g ∧ g ≤ d) ∨ (m - 1 ≤ g ∧ g ≤ L - 2) → (Eg g).card = 0 := by
    intro g hg; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hpE := (Finset.mem_filter.mp hp).1
    have hpg := (Finset.mem_filter.mp hp).2
    have hadj := (Finset.mem_filter.mp hpE).2
    have hp2eq : p.2 = ⟨(p.1.val + g) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp
      have hp1lt := p.1.isLt; have hp2lt := p.2.isLt
      have hmod1 : (p.2.val + L - p.1.val) % L = if p.1.val ≤ p.2.val then p.2.val - p.1.val else p.2.val + L - p.1.val := by
        split_ifs with hle
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show p.2.val + L - p.1.val - L = p.2.val - p.1.val by omega]; exact Nat.mod_eq_of_lt (by omega))
        · exact Nat.mod_eq_of_lt (by omega)
      rw [← hpg, hmod1]; split_ifs with hle
      · rw [show p.1.val + (p.2.val - p.1.val) = p.2.val by omega, Nat.mod_eq_of_lt hp2lt]
      · rw [show p.1.val + (p.2.val + L - p.1.val) = p.2.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp2lt]
    rw [hp2eq] at hadj
    rcases hg with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hno_small p.1 g h1' h2' hadj
    · exact hno_big p.1 g h1' h2' hadj
  have hEg_half : ∀ g, d + 1 ≤ g → g ≤ m - 2 → 2 * (Eg g).card ≤ L := by
    intro g hgd hgm
    let Ag : Finset (Fin L) := (Eg g).image Prod.fst
    have hAg_eq : Ag.card = (Eg g).card := by
      apply Finset.card_image_of_injOn
      intro p1 hp1 p2 hp2 hfst
      have hg1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have hg2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      have hp1lt := p1.1.isLt; have hp1r := p1.2.isLt; have hp2r := p2.2.isLt
      have hfeq : p1.1 = p2.1 := hfst; rw [hfeq] at hg1; rw [← hg2] at hg1
      have hmod1 : (p1.2.val + L - p2.1.val) % L = if p2.1.val ≤ p1.2.val then p1.2.val - p2.1.val else p1.2.val + L - p2.1.val := by
        split_ifs with hle
        · have : p1.2.val + L - p2.1.val = (p1.2.val - p2.1.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (p2.2.val + L - p2.1.val) % L = if p2.1.val ≤ p2.2.val then p2.2.val - p2.1.val else p2.2.val + L - p2.1.val := by
        split_ifs with hle
        · have : p2.2.val + L - p2.1.val = (p2.2.val - p2.1.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2] at hg1
      exact Prod.ext hfeq (Fin.ext (by split_ifs at hg1 <;> omega))
    have hAg_adj : ∀ a ∈ Ag, G.Adj (Sum.inl a) (Sum.inr ⟨(a.val + g) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro a ha; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      have hpE := (Finset.mem_filter.mp hp).1; have hpg := (Finset.mem_filter.mp hp).2
      have hadj := (Finset.mem_filter.mp hpE).2
      have hp2eq : p.2 = ⟨(p.1.val + g) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        have hp1lt := p.1.isLt; have hp2lt := p.2.isLt
        have hmod1 : (p.2.val + L - p.1.val) % L = if p.1.val ≤ p.2.val then p.2.val - p.1.val else p.2.val + L - p.1.val := by
          split_ifs with hle
          · have : p.2.val + L - p.1.val = (p.2.val - p.1.val) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [← hpg, hmod1]; split_ifs with hle
        · have : p.1.val + (p.2.val - p.1.val) = p.2.val := by omega
          rw [this, Nat.mod_eq_of_lt hp2lt]
        · have : p.1.val + (p.2.val + L - p.1.val) = p.2.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp2lt]
      rw [← hp2eq]; exact hadj
    let sh : Fin L → Fin L := fun a => ⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hsh_inj : Function.Injective sh := by
      intro x y hxy; have hv := Fin.mk.inj hxy
      have hx := x.isLt; have hy := y.isLt
      have h1' : (x.val + 1) % L = if x.val + 1 < L then x.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : x.val + 1 = L := by omega
          rw [this, Nat.mod_self]
      have h2' : (y.val + 1) % L = if y.val + 1 < L then y.val + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : y.val + 1 = L := by omega
          rw [this, Nat.mod_self]
      rw [h1', h2'] at hv; split_ifs at hv <;> exact Fin.ext (by omega)
    have hdisj : Disjoint Ag (Ag.image sh) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb2
      have h1' := hAg_adj a ha
      have h2' := hAg_adj (sh a) hb1
      have heq : (⟨((sh a).val + g) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(a.val + 1 + g) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [sh]
        rw [Nat.add_mod (_ % L) g L, Nat.mod_mod, ← Nat.add_mod]
      rw [heq] at h2'
      exact h1shift a g hgd hgm h1' h2'
    have hun : (Ag ∪ Ag.image sh).card ≤ L := by
      calc (Ag ∪ Ag.image sh).card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
        _ = L := Fintype.card_fin L
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hsh_inj, hAg_eq] at hun
    omega
  -- Sum `2 * (Eg g).card` over `g ∈ Finset.range L`!
  have h2sum : 2 * E.card ≤ ∑ g ∈ Finset.range L, 2 * (Eg g).card := by
    rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 2 hE_sum
  have hbound : ∑ g ∈ Finset.range L, 2 * (Eg g).card ≤
      ∑ g ∈ Finset.range L, (if g = 0 ∨ g = L - 1 then 2 * L else if d + 1 ≤ g ∧ g ≤ m - 2 then L else 0) := by
    apply Finset.sum_le_sum; intro g hg; have hgL := Finset.mem_range.mp hg
    split_ifs with h0l hmid
    · have := hEg_le_L g; omega
    · exact hEg_half g hmid.1 hmid.2
    · have : (1 ≤ g ∧ g ≤ d) ∨ (m - 1 ≤ g ∧ g ≤ L - 2) := by omega
      rw [hEg_zero g this]
  -- Evaluate the RHS sum!
  have hrhs : ∑ g ∈ Finset.range L, (if g = 0 ∨ g = L - 1 then 2 * L else if d + 1 ≤ g ∧ g ≤ m - 2 then L else 0) =
      if d ≤ m - 2 then 4 * L + (m - 2 - d) * L else 4 * L := by
    have hsplit : ∑ g ∈ Finset.range L, (if g = 0 ∨ g = L - 1 then 2 * L else if d + 1 ≤ g ∧ g ≤ m - 2 then L else 0) =
        (∑ g ∈ Finset.range L, if g = 0 ∨ g = L - 1 then 2 * L else 0) +
        (∑ g ∈ Finset.range L, if d + 1 ≤ g ∧ g ≤ m - 2 then L else 0) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro g hg
      have hgL := Finset.mem_range.mp hg
      by_cases h0 : g = 0 ∨ g = L - 1
      · rw [if_pos h0, if_pos h0, if_neg (by omega), add_zero]
      · rw [if_neg h0, if_neg h0, zero_add]
    rw [hsplit]
    have h0L_sum : (∑ g ∈ Finset.range L, if g = 0 ∨ g = L - 1 then 2 * L else 0) = 4 * L := by
      rw [← Finset.sum_filter]
      have hflt : (Finset.range L).filter (fun g => g = 0 ∨ g = L - 1) = {0, L - 1} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, h⟩; exact h
        · rintro (rfl | rfl) <;> refine ⟨by omega, by omega⟩
      rw [hflt, Finset.sum_pair (by omega : 0 ≠ L - 1)]; ring
    have hmid_sum : (∑ g ∈ Finset.range L, if d + 1 ≤ g ∧ g ≤ m - 2 then L else 0) =
        if d ≤ m - 2 then (m - 2 - d) * L else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      split_ifs with hdm
      · have hflt : (Finset.range L).filter (fun g => d + 1 ≤ g ∧ g ≤ m - 2) = Finset.Icc (d + 1) (m - 2) := by
          ext g; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          constructor
          · intro ⟨_, h⟩; exact h
          · intro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
        rw [hflt, Nat.card_Icc]; congr 1; omega
      · have hflt : (Finset.range L).filter (fun g => d + 1 ≤ g ∧ g ≤ m - 2) = ∅ := by
          ext g; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hflt, Finset.card_empty, zero_mul]
    rw [h0L_sum, hmid_sum]; split_ifs <;> omega
  dsimp only [E, L] at h2sum hbound hrhs
  exact le_trans (le_trans h2sum hbound) (le_of_eq hrhs)

/-! ### Part 4: 2-Row Universal Cross-Cycle Bound (`e(C_1, C_2)` for ALL `1 <= d_1 <= d_2`) -/

/-- Pure 2-row deterministic rectangle lemma on `E ⊆ Fin L2 × Fin L1`:
if `E` satisfies Rule B (for all `2 <= a <= d1 + 1`, `t = i - p` satisfies `a_max(t) < a_min(t + a)`)
and Reverse-Rule B (for `s = i + p`, `b_max(s) < b_min(s + 2)`), then
`2 * E.card <= L2 * alpha(L1; {2..d1+1}) + 3 * (L1 + L2)`. -/
private lemma two_row_rect_bound {L1 L2 d1 : ℕ} (hL1 : 6 ≤ L1) (hL2 : 6 ≤ L2) (hd1 : 1 ≤ d1)
    (E : Finset (Fin L2 × Fin L1))
    (hRuleB : ∀ p1 ∈ E, ∀ p2 ∈ E, ∀ a : ℕ, 2 ≤ a → a ≤ d1 + 1 →
      (p1.1.val : ℤ) - (p1.2.val : ℤ) + (a : ℤ) = (p2.1.val : ℤ) - (p2.2.val : ℤ) →
      p1.1.val < p2.1.val)
    (hRevB : ∀ p1 ∈ E, ∀ p2 ∈ E,
      p1.1.val + p1.2.val + 2 = p2.1.val + p2.2.val → p1.1.val < p2.1.val) :
    2 * E.card ≤ L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2) := by
  set α := 2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))
  -- Shifted `t`-index `t_idx(i, p) = i + L1 - 1 - p ∈ [0, L1 + L2 - 2]` (nonnegative!)
  let tidx : Fin L2 × Fin L1 → ℕ := fun p => p.1.val + L1 - 1 - p.2.val
  let sidx : Fin L2 × Fin L1 → ℕ := fun p => p.1.val + p.2.val
  have htidx_lt : ∀ p : Fin L2 × Fin L1, tidx p < L1 + L2 := by
    intro p; have := p.1.isLt; have := p.2.isLt; dsimp [tidx]; omega
  have hsidx_lt : ∀ p : Fin L2 × Fin L1, sidx p < L1 + L2 := by
    intro p; have := p.1.isLt; have := p.2.isLt; dsimp [sidx]; omega
  -- For each `t ∈ range (L1 + L2)` and `s ∈ range (L1 + L2)`, define diagonal sets `Dt t`, `Ds s`
  let Dt : ℕ → Finset (Fin L2 × Fin L1) := fun t => E.filter (fun p => tidx p = t)
  let Ds : ℕ → Finset (Fin L2 × Fin L1) := fun s => E.filter (fun p => sidx p = s)
  -- Active `t`-span predicate: `r ∈ I_t` iff `∃ p1 p2 ∈ Dt t, p1.1 <= r <= p2.1`
  let inIt : ℕ → ℕ → Prop := fun t r =>
    (∃ p1 ∈ Dt t, p1.1.val ≤ r) ∧ (∃ p2 ∈ Dt t, r ≤ p2.1.val)
  let inJs : ℕ → ℕ → Prop := fun s r =>
    (∃ p1 ∈ Ds s, p1.1.val ≤ r) ∧ (∃ p2 ∈ Ds s, r ≤ p2.1.val)
  -- At every row `r < L2`, `Ar := {t ∈ range (L1 + L2) | inIt t r}` has `Ar.card <= α`!
  have hAr_le : ∀ r : ℕ, r < L2 → ((Finset.range (L1 + L2)).filter (fun t => inIt t r)).card ≤ α := by
    intro r hr
    refine linear_forb_card_le hd1 (lo := r) (L := L1) _ ?_ ?_
    · intro t ht
      obtain ⟨_, ⟨p1, hp1, h1le⟩, ⟨p2, hp2, hrle2⟩⟩ := Finset.mem_filter.mp ht
      have ht1 := (Finset.mem_filter.mp hp1).2; have ht2 := (Finset.mem_filter.mp hp2).2
      have h1lt := p1.2.isLt; have h2lt := p2.2.isLt; dsimp [tidx] at ht1 ht2
      omega
    · intro t1 ht1 t2 ht2 h12
      by_contra hbad; push Not at hbad
      obtain ⟨_, ⟨p1, hp1, _⟩, ⟨p2, hp2, hrle2⟩⟩ := Finset.mem_filter.mp ht1
      obtain ⟨_, ⟨q1, hq1, hq1le⟩, ⟨q2, hq2, _⟩⟩ := Finset.mem_filter.mp ht2
      have hp2E := (Finset.mem_filter.mp hp2).1; have hp2t := (Finset.mem_filter.mp hp2).2
      have hq1E := (Finset.mem_filter.mp hq1).1; have hq1t := (Finset.mem_filter.mp hq1).2
      have hlt := hRuleB p2 hp2E q1 hq1E (t2 - t1) hbad.1 hbad.2 (by
        dsimp [tidx] at hp2t hq1t; have := p2.2.isLt; have := q1.2.isLt; omega)
      omega
  -- At every row `r < L2`, `inJs s r` and `inJs (s + 2) r` cannot BOTH hold!
  have hJs_no2 : ∀ r s : ℕ, inJs s r → ¬ inJs (s + 2) r := by
    intro r s ⟨_, ⟨p2, hp2, hrle2⟩⟩ ⟨⟨q1, hq1, hq1le⟩, _⟩
    have hp2E := (Finset.mem_filter.mp hp2).1; have hp2s := (Finset.mem_filter.mp hp2).2
    have hq1E := (Finset.mem_filter.mp hq1).1; have hq1s := (Finset.mem_filter.mp hq1).2
    have hlt := hRevB p2 hp2E q1 hq1E (by dsimp [sidx] at hp2s hq1s; omega)
    omega
  -- Now classify every `(p, b) ∈ E ×ˢ {false, true}` (size `2 * E.card`) into 4 buckets:
  -- For `b = false` (`r = p.1.val`, "upper" slot of `p` in strip `{r, r+1}`):
  --   - if `r = L2 - 1` or `∀ q ∈ Ds (sidx p), q.1.val ≤ r` (so `p` is `b_max(s)`!): bucket `B_smax` (size <= L1 + L2)
  --   - else `p` lies in `B_main` indexed by `(r, tidx p)`!
  -- For `b = true` (`r = p.1.val - 1`, "lower" slot of `p` in strip `{r, r+1}`):
  --   - if `p.1.val = 0` or `∀ q ∈ Dt (tidx p), p.1.val ≤ q.1.val` (`p` is `a_min(t)`!): bucket `B_tmin` (size <= L1 + L2)
  --   - else if `∀ q ∈ Ds (sidx p), p.1.val ≤ q.1.val` (`p` is `b_min(s)`!): bucket `B_smin` (size <= L1 + L2)
  --   - else `p` lies in `B_main` indexed by `(p.1.val - 1, tidx p)`!
  -- KEY: `(r, t)` can NEVER be hit by BOTH `(p0, false)` (with `p0.1 = r, tidx p0 = t`) AND `(p1, true)` (with `p1.1 = r + 1, tidx p1 = t`)!
  -- Why? Because `(p0, false) ∈ B_main` means `∃ q ∈ Ds (sidx p0), r < q.1` => `inJs (sidx p0) r` AND `inJs (sidx p0) (r + 1)` (actually just `inJs (sidx p0) r`!),
  -- Wait: `(p0, false)` has `s0 = r + p0.2`, `q0 ∈ Ds s0` with `q0.1 ≥ r + 1` => `inJs s0 (r + 1)`? Wait: `p0.1 = r ≤ r + 1` and `q0.1 ≥ r + 1`, YES `inJs s0 (r + 1)`!
  -- AND `(p1, true) ∈ B_main` has `p1.1 = r + 1`, `s1 = (r + 1) + p1.2 = s0 + 2` (since `tidx p1 = tidx p0` => `p1.2 = p0.2 + 1`!),
  -- and `∃ q1 ∈ Ds s1, q1.1 < r + 1` => `q1.1 ≤ r` and `p1.1 = r + 1 ≥ r`, so `inJs s1 r` AND `inJs s1 (r + 1)` — Wait: `p1.1 = r + 1` gives `inJs s1 (r + 1)`!!
  -- BOTH `inJs s0 (r + 1)` AND `inJs (s0 + 2) (r + 1)` HOLD — CONTRADICTION TO `hJs_no2`!!
  let isSmax : Fin L2 × Fin L1 → Prop := fun p => ∀ q ∈ Ds (sidx p), q.1.val ≤ p.1.val
  let isTmin : Fin L2 × Fin L1 → Prop := fun p => ∀ q ∈ Dt (tidx p), p.1.val ≤ q.1.val
  let isSmin : Fin L2 × Fin L1 → Prop := fun p => ∀ q ∈ Ds (sidx p), p.1.val ≤ q.1.val
  let B_smax := E.filter isSmax
  let B_tmin := E.filter isTmin
  let B_smin := E.filter isSmin
  let M0 := E.filter (fun p => ¬ isSmax p)
  let M1 := E.filter (fun p => ¬ isTmin p ∧ ¬ isSmin p)
  have hcard_split : 2 * E.card ≤ B_smax.card + B_tmin.card + B_smin.card + M0.card + M1.card := by
    have h1 : E.card ≤ B_smax.card + M0.card := by
      have : E = B_smax ∪ M0 := by ext p; simp [B_smax, M0]; tauto
      rw [this]; exact Finset.card_union_le _ _
    have h2 : E.card ≤ B_tmin.card + B_smin.card + M1.card := by
      have : E ⊆ B_tmin ∪ B_smin ∪ M1 := by
        intro p hp; simp only [B_tmin, B_smin, M1, Finset.mem_union, Finset.mem_filter]; tauto
      exact le_trans (Finset.card_le_card this) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hBsmax_le : B_smax.card ≤ L1 + L2 := by
    refine le_trans (Finset.card_le_card_of_injOn sidx
      (fun p _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hsidx_lt p))) ?_) (by simp)
    intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp1)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp2)
    have hle1 : p2.1.val ≤ p1.1.val := h1.2 p2 (Finset.mem_filter.mpr ⟨h2.1, heq.symm⟩)
    have hle2 : p1.1.val ≤ p2.1.val := h2.2 p1 (Finset.mem_filter.mpr ⟨h1.1, heq⟩)
    dsimp [sidx] at heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hBtmin_le : B_tmin.card ≤ L1 + L2 := by
    refine le_trans (Finset.card_le_card_of_injOn tidx
      (fun p _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (htidx_lt p))) ?_) (by simp)
    intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp1)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp2)
    have hle1 : p1.1.val ≤ p2.1.val := h1.2 p2 (Finset.mem_filter.mpr ⟨h2.1, heq.symm⟩)
    have hle2 : p2.1.val ≤ p1.1.val := h2.2 p1 (Finset.mem_filter.mpr ⟨h1.1, heq⟩)
    dsimp [tidx] at heq; have := p1.2.isLt; have := p2.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hBsmin_le : B_smin.card ≤ L1 + L2 := by
    refine le_trans (Finset.card_le_card_of_injOn sidx
      (fun p _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hsidx_lt p))) ?_) (by simp)
    intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp1)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp2)
    have hle1 : p1.1.val ≤ p2.1.val := h1.2 p2 (Finset.mem_filter.mpr ⟨h2.1, heq.symm⟩)
    have hle2 : p2.1.val ≤ p1.1.val := h2.2 p1 (Finset.mem_filter.mpr ⟨h1.1, heq⟩)
    dsimp [sidx] at heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  -- Map `M0` via `p |-> (p.1.val, tidx p)` and `M1` via `p |-> (p.1.val - 1, tidx p)` into
  -- `U := (range L2).sigma (fun r => (range (L1 + L2)).filter (fun t => inIt t r))`!
  let I0 : Finset (ℕ × ℕ) := M0.image (fun p => (p.1.val, tidx p))
  let I1 : Finset (ℕ × ℕ) := M1.image (fun p => (p.1.val - 1, tidx p))
  have hI0_eq : I0.card = M0.card := by
    apply Finset.card_image_of_injOn; intro p1 _ p2 _ heq
    simp only [Prod.mk.injEq] at heq; dsimp [tidx] at heq
    have := p1.2.isLt; have := p2.2.isLt
    exact Prod.ext (Fin.ext heq.1) (Fin.ext (by omega))
  have hI1_eq : I1.card = M1.card := by
    apply Finset.card_image_of_injOn; intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2.1
    dsimp [isTmin] at h1 h2; push Not at h1 h2
    obtain ⟨q1, _, hq1lt⟩ := h1; obtain ⟨q2, _, hq2lt⟩ := h2
    simp only [Prod.mk.injEq] at heq; dsimp [tidx] at heq
    have := p1.2.isLt; have := p2.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hdisj01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hx0
    obtain ⟨p1, hp1, heq⟩ := Finset.mem_image.mp hx1
    simp only [Prod.mk.injEq] at heq
    have hp0E := (Finset.mem_filter.mp hp0).1
    have hns0 := (Finset.mem_filter.mp hp0).2
    have hp1E := (Finset.mem_filter.mp hp1).1
    have hnt1 := (Finset.mem_filter.mp hp1).2.1
    have hns1 := (Finset.mem_filter.mp hp1).2.2
    dsimp [isSmax] at hns0; push Not at hns0
    dsimp [isTmin] at hnt1; push Not at hnt1
    dsimp [isSmin] at hns1; push Not at hns1
    obtain ⟨q0, hq0Ds, hq0gt⟩ := hns0
    obtain ⟨_, _, hqt1⟩ := hnt1
    obtain ⟨q1, hq1Ds, hq1lt⟩ := hns1
    have hp1_eq : p1.1.val = p0.1.val + 1 := by omega
    have hs_eq : sidx p1 = sidx p0 + 2 := by
      dsimp [tidx, sidx] at heq ⊢; have := p0.2.isLt; have := p1.2.isLt; omega
    have hJs0 : inJs (sidx p0) (p0.1.val + 1) :=
      ⟨⟨p0, Finset.mem_filter.mpr ⟨hp0E, rfl⟩, by omega⟩, ⟨q0, hq0Ds, by omega⟩⟩
    have hJs1 : inJs (sidx p0 + 2) (p0.1.val + 1) := by
      rw [← hs_eq]
      exact ⟨⟨q1, hq1Ds, by omega⟩, ⟨p1, Finset.mem_filter.mpr ⟨hp1E, rfl⟩, by omega⟩⟩
    exact hJs_no2 (p0.1.val + 1) (sidx p0) hJs0 hJs1
  let U : Finset (ℕ × ℕ) := (Finset.range L2).biUnion
    (fun r => ((Finset.range (L1 + L2)).filter (fun t => inIt t r)).image (fun t => (r, t)))
  have hI0_sub : I0 ⊆ U := by
    intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpE := (Finset.mem_filter.mp hp).1
    refine Finset.mem_biUnion.mpr ⟨p.1.val, Finset.mem_range.mpr p.1.isLt,
      Finset.mem_image.mpr ⟨tidx p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (htidx_lt p),
        ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩, le_rfl⟩, ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩, le_rfl⟩⟩, rfl⟩⟩
  have hI1_sub : I1 ⊆ U := by
    intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpE := (Finset.mem_filter.mp hp).1
    have hnt := (Finset.mem_filter.mp hp).2.1
    dsimp [isTmin] at hnt; push Not at hnt
    obtain ⟨q, hqDt, hqlt⟩ := hnt
    refine Finset.mem_biUnion.mpr ⟨p.1.val - 1, Finset.mem_range.mpr (by have := p.1.isLt; omega),
      Finset.mem_image.mpr ⟨tidx p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (htidx_lt p),
        ⟨q, hqDt, by omega⟩, ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩, by omega⟩⟩, rfl⟩⟩
  have hU_le : U.card ≤ L2 * α := by
    calc U.card ≤ ∑ r ∈ Finset.range L2,
            (((Finset.range (L1 + L2)).filter (fun t => inIt t r)).image (fun t => (r, t))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Finset.range L2, ((Finset.range (L1 + L2)).filter (fun t => inIt t r)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _r ∈ Finset.range L2, α :=
          Finset.sum_le_sum (fun r hr => hAr_le r (Finset.mem_range.mp hr))
      _ = L2 * α := by simp
  have hM01 : M0.card + M1.card ≤ L2 * α := by
    calc M0.card + M1.card = I0.card + I1.card := by rw [hI0_eq, hI1_eq]
      _ = (I0 ∪ I1).card := (Finset.card_union_of_disjoint hdisj01).symm
      _ ≤ U.card := Finset.card_le_card (Finset.union_subset hI0_sub hI1_sub)
      _ ≤ L2 * α := hU_le
  omega

/-- Single direction of cross-cycle edges `E_1 = E(A(C_2), Y(C_1))` obeys Rule B and Reverse-Rule B. -/
private lemma cross_dir_bound {m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (G : SimpleGraph (Fin (m + d1 + (m + d2)) ⊕ Fin (m + d1 + (m + d2))))
    (h1a : ∀ i : Fin (m + d1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (h2a : ∀ i : Fin (m + d2), G.Adj (Sum.inl ⟨m + d1 + i.val, by omega⟩) (Sum.inr ⟨m + d1 + i.val, by omega⟩))
    (h2b : ∀ i : Fin (m + d2), G.Adj (Sum.inr ⟨m + d1 + i.val, by omega⟩)
      (Sum.inl ⟨m + d1 + (i.val + 1) % (m + d2), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d2); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ G)) :
    2 * (Finset.univ.filter fun p : Fin (m + d2) × Fin (m + d1) =>
      G.Adj (Sum.inl ⟨m + d1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤
      (m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * (m + d1 + (m + d2)) := by
  let L1 := m + d1; let L2 := m + d2
  let E := Finset.univ.filter fun p : Fin L2 × Fin L1 =>
    G.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)
  change 2 * E.card ≤ L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2)
  refine two_row_rect_bound (by omega) (by omega) hd1 E ?_ ?_
  · -- Rule B: if `p1.1 - p1.2 + a = p2.1 - p2.2` (`2 <= a <= d1 + 1`) and `p1.1 >= p2.1`, build `C_{2(L1 + 1 - a)}`!
    intro p1 hp1 p2 hp2 a ha1 ha2 hdiff
    by_contra hge; push Not at hge
    set dx := p1.1.val - p2.1.val
    have hp1l := p1.1.isLt; have hp1r := p1.2.isLt; have hp2l := p2.1.isLt; have hp2r := p2.2.isLt
    have hdy : p1.2.val - p2.2.val = dx + a := by omega
    have hdx_lt : dx < L1 := by omega
    set k := L1 + 1 - a
    have hk_ge : m ≤ k := by omega
    have hk_lt : k < L1 := by omega
    have hed1 := (Finset.mem_filter.mp hp1).2
    have hed2 := (Finset.mem_filter.mp hp2).2
    -- Cycle `C_{2k}`:
    -- `t = 0..dx - 1`: `u t = inl (L1 + p2.1 + t)`, `v t = inr (L1 + p2.1 + t)`
    -- `t = dx`: `u dx = inl (L1 + p1.1)`, `v dx = inr p1.2`
    -- `t = dx + 1 .. k - 1`: `u t = inl ((p1.2 + (t - dx)) % L1)`, `v t = inr ((p1.2 + (t - dx)) % L1)`
    -- Closing edge `v (k - 1) -> u 0`? Wait: `v (k - 1) = inr ((p1.2 + (L1 - a - dx)) % L1) = inr p2.2`, which is adjacent to `u 0 = inl (L1 + p2.1)`!!
    let u : Fin k → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun t =>
      if h : t.val ≤ dx then Sum.inl ⟨L1 + (p2.1.val + t.val), by omega⟩
      else Sum.inl ⟨(p1.2.val + (t.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + (t.val - dx)) (by omega : 0 < L1); omega⟩
    let v : Fin k → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun t =>
      if h : t.val < dx then Sum.inr ⟨L1 + (p2.1.val + t.val), by omega⟩
      else Sum.inr ⟨(p1.2.val + (t.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + (t.val - dx)) (by omega : 0 < L1); omega⟩
    have hmod_inj : ∀ s1 s2 : ℕ, s1 < L1 → s2 < L1 → (p1.2.val + s1) % L1 = (p1.2.val + s2) % L1 → s1 = s2 := by
      intro s1 s2 hs1 hs2 heq
      have h1' : (p1.2.val + s1) % L1 = if p1.2.val + s1 < L1 then p1.2.val + s1 else p1.2.val + s1 - L1 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2' : (p1.2.val + s2) % L1 = if p1.2.val + s2 < L1 then p1.2.val + s2 else p1.2.val + s2 - L1 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1', h2'] at heq; split_ifs at heq <;> omega
    refine hno k hk_ge hk_lt (cycle_of_alt (by omega) u v ?_ ?_ ?_ ?_ ?_)
    · intro x y hxy; dsimp only [u] at hxy; have hx := x.isLt; have hy := y.isLt
      split_ifs at hxy with hx1 hy1 hy1'
      · have := Fin.mk.inj (Sum.inl.inj hxy); exact Fin.ext (by omega)
      · have := Fin.mk.inj (Sum.inl.inj hxy); have := Nat.mod_lt (p1.2.val + (y.val - dx)) (by omega : 0 < L1); omega
      · have := Fin.mk.inj (Sum.inl.inj hxy); have := Nat.mod_lt (p1.2.val + (x.val - dx)) (by omega : 0 < L1); omega
      · have hv := Fin.mk.inj (Sum.inl.inj hxy)
        have := hmod_inj (x.val - dx) (y.val - dx) (by omega) (by omega) hv; exact Fin.ext (by omega)
    · intro x y hxy; dsimp only [v] at hxy; have hx := x.isLt; have hy := y.isLt
      split_ifs at hxy with hx1 hy1 hy1'
      · have := Fin.mk.inj (Sum.inr.inj hxy); exact Fin.ext (by omega)
      · have := Fin.mk.inj (Sum.inr.inj hxy); have := Nat.mod_lt (p1.2.val + (y.val - dx)) (by omega : 0 < L1); omega
      · have := Fin.mk.inj (Sum.inr.inj hxy); have := Nat.mod_lt (p1.2.val + (x.val - dx)) (by omega : 0 < L1); omega
      · have hv := Fin.mk.inj (Sum.inr.inj hxy)
        have := hmod_inj (x.val - dx) (y.val - dx) (by omega) (by omega) hv; exact Fin.ext (by omega)
    · intro i j h; dsimp only [u, v] at h; split_ifs at h <;> cases h
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hlt : i.val < dx
      · rw [dif_pos (by omega), dif_pos hlt]; exact h2a ⟨p2.1.val + i.val, by omega⟩
      · by_cases heq : i.val = dx
        · rw [dif_pos (by omega), dif_neg hlt]
          have h1' : (⟨L1 + (p2.1.val + i.val), by omega⟩ : Fin (L1 + L2)) = ⟨L1 + p1.1.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2' : (⟨(p1.2.val + (i.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + (i.val - dx)) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨p1.2.val, by omega⟩ := Fin.ext (by dsimp; rw [heq, Nat.sub_self, add_zero, Nat.mod_eq_of_lt hp1r])
          rw [h1', h2']; exact hed1
        · rw [dif_neg (by omega), dif_neg hlt]
          exact h1a ⟨(p1.2.val + (i.val - dx)) % L1, Nat.mod_lt _ (by omega)⟩
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hlast : i.val + 1 = k
      · have hmod0 : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod0]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have h1' : (⟨(p1.2.val + (i.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + (i.val - dx)) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
            ⟨p2.2.val, by omega⟩ := by
          apply Fin.ext; dsimp
          have : p1.2.val + (i.val - dx) = p2.2.val + L1 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp2r]
        have h2' : (⟨L1 + (p2.1.val + 0), by omega⟩ : Fin (L1 + L2)) = ⟨L1 + p2.1.val, by omega⟩ :=
          Fin.ext (by simp)
        rw [h1', h2']; exact hed2.symm
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        by_cases hlt : i.val < dx
        · rw [dif_pos hlt, dif_pos (by omega)]
          have hstep := h2b ⟨p2.1.val + i.val, by omega⟩
          have h1' : (⟨L1 + (p2.1.val + i.val + 1) % L2, by have := Nat.mod_lt (p2.1.val + i.val + 1) (by omega : 0 < L2); omega⟩ : Fin (L1 + L2)) =
              ⟨L1 + (p2.1.val + (i.val + 1)), by omega⟩ := by
            apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1'] at hstep; exact hstep
        · rw [dif_neg hlt, dif_neg (by omega)]
          have hstep := h1b ⟨(p1.2.val + (i.val - dx)) % L1, Nat.mod_lt _ (by omega)⟩
          have h1' : (⟨((p1.2.val + (i.val - dx)) % L1 + 1) % L1, by have := Nat.mod_lt ((p1.2.val + (i.val - dx)) % L1 + 1) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨(p1.2.val + (i.val + 1 - dx)) % L1, by have := Nat.mod_lt (p1.2.val + (i.val + 1 - dx)) (by omega : 0 < L1); omega⟩ := by
            apply Fin.ext; dsimp
            rw [Nat.add_mod (_ % L1) 1 L1, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [h1'] at hstep; exact hstep
  · -- Reverse-Rule B: if `p1.1 + p1.2 + 2 = p2.1 + p2.2` and `p1.1 >= p2.1`, build `C_{2(L1 - 1)}`!
    intro p1 hp1 p2 hp2 hsum
    by_contra hge; push Not at hge
    set dx := p1.1.val - p2.1.val
    have hp1l := p1.1.isLt; have hp1r := p1.2.isLt; have hp2l := p2.1.isLt; have hp2r := p2.2.isLt
    have hdy : p2.2.val - p1.2.val = dx + 2 := by omega
    set k := L1 - 1
    have hk_ge : m ≤ k := by omega
    have hk_lt : k < L1 := by omega
    have hed1 := (Finset.mem_filter.mp hp1).2
    have hed2 := (Finset.mem_filter.mp hp2).2
    -- Walk forward on `C_2` from `p2.1` to `p1.1` (`dx` steps), cross `hed1` to `inr p1.2`,
    -- then walk BACKWARD on `C_1` (`L1 - 2 - dx` steps) from `inr p1.2` to `inr p2.2`, cross `hed2` to `inl p2.1`!
    -- Specifically, `v_idx(t) = (p1.2 + L1 - (t - dx)) % L1` for `t >= dx`:
    -- At `t = dx`: `v dx = inr p1.2`; `t = dx + 1`: `u (dx + 1) = inl p1.2` (since `inr p1.2 ~ inl p1.2`!), `v (dx + 1) = inr (p1.2 - 1)` (since `inl p1.2 ~ inr (p1.2 - 1)`!)
    -- At `t = k - 1 = L1 - 2`: `v (k - 1) = inr ((p1.2 + L1 - (L1 - 2 - dx)) % L1) = inr ((p1.2 + dx + 2) % L1) = inr p2.2`!
    let u : Fin k → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun t =>
      if h : t.val ≤ dx then Sum.inl ⟨L1 + (p2.1.val + t.val), by omega⟩
      else Sum.inl ⟨(p1.2.val + L1 + 1 - (t.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + L1 + 1 - (t.val - dx)) (by omega : 0 < L1); omega⟩
    let v : Fin k → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun t =>
      if h : t.val < dx then Sum.inr ⟨L1 + (p2.1.val + t.val), by omega⟩
      else Sum.inr ⟨(p1.2.val + L1 - (t.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + L1 - (t.val - dx)) (by omega : 0 < L1); omega⟩
    have hmod_inj : ∀ s1 s2 : ℕ, s1 < L1 → s2 < L1 → (p1.2.val + s1) % L1 = (p1.2.val + s2) % L1 → s1 = s2 := by
      intro s1 s2 hs1 hs2 heq
      have h1' : (p1.2.val + s1) % L1 = if p1.2.val + s1 < L1 then p1.2.val + s1 else p1.2.val + s1 - L1 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2' : (p1.2.val + s2) % L1 = if p1.2.val + s2 < L1 then p1.2.val + s2 else p1.2.val + s2 - L1 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1', h2'] at heq; split_ifs at heq <;> omega
    refine hno k hk_ge hk_lt (cycle_of_alt (by omega) u v ?_ ?_ ?_ ?_ ?_)
    · intro x y hxy; dsimp only [u] at hxy; have hx := x.isLt; have hy := y.isLt
      split_ifs at hxy with hx1 hy1 hy1'
      · have := Fin.mk.inj (Sum.inl.inj hxy); exact Fin.ext (by omega)
      · have := Fin.mk.inj (Sum.inl.inj hxy); have := Nat.mod_lt (p1.2.val + L1 + 1 - (y.val - dx)) (by omega : 0 < L1); omega
      · have := Fin.mk.inj (Sum.inl.inj hxy); have := Nat.mod_lt (p1.2.val + L1 + 1 - (x.val - dx)) (by omega : 0 < L1); omega
      · have hv := Fin.mk.inj (Sum.inl.inj hxy)
        have h1' : (p1.2.val + L1 + 1 - (x.val - dx)) % L1 = (p1.2.val + (L1 + 1 - (x.val - dx)) % L1) % L1 := by
          have : p1.2.val + L1 + 1 - (x.val - dx) = p1.2.val + (L1 + 1 - (x.val - dx)) := by omega
          rw [this, Nat.add_mod, Nat.add_mod p1.2.val (_ % L1), Nat.mod_mod]
        have h2' : (p1.2.val + L1 + 1 - (y.val - dx)) % L1 = (p1.2.val + (L1 + 1 - (y.val - dx)) % L1) % L1 := by
          have : p1.2.val + L1 + 1 - (y.val - dx) = p1.2.val + (L1 + 1 - (y.val - dx)) := by omega
          rw [this, Nat.add_mod, Nat.add_mod p1.2.val (_ % L1), Nat.mod_mod]
        rw [h1', h2'] at hv
        have he := hmod_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hv
        have hm1 : (L1 + 1 - (x.val - dx)) % L1 = if x.val = dx + 1 then 0 else L1 + 1 - (x.val - dx) := by
          split_ifs with h1
          · have : L1 + 1 - (x.val - dx) = L1 := by omega
            rw [this, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (L1 + 1 - (y.val - dx)) % L1 = if y.val = dx + 1 then 0 else L1 + 1 - (y.val - dx) := by
          split_ifs with h1
          · have : L1 + 1 - (y.val - dx) = L1 := by omega
            rw [this, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2] at he; split_ifs at he <;> exact Fin.ext (by omega)
    · intro x y hxy; dsimp only [v] at hxy; have hx := x.isLt; have hy := y.isLt
      split_ifs at hxy with hx1 hy1 hy1'
      · have := Fin.mk.inj (Sum.inr.inj hxy); exact Fin.ext (by omega)
      · have := Fin.mk.inj (Sum.inr.inj hxy); have := Nat.mod_lt (p1.2.val + L1 - (y.val - dx)) (by omega : 0 < L1); omega
      · have := Fin.mk.inj (Sum.inr.inj hxy); have := Nat.mod_lt (p1.2.val + L1 - (x.val - dx)) (by omega : 0 < L1); omega
      · have hv := Fin.mk.inj (Sum.inr.inj hxy)
        have h1' : (p1.2.val + L1 - (x.val - dx)) % L1 = (p1.2.val + (L1 - (x.val - dx)) % L1) % L1 := by
          have : p1.2.val + L1 - (x.val - dx) = p1.2.val + (L1 - (x.val - dx)) := by omega
          rw [this, Nat.add_mod, Nat.add_mod p1.2.val (_ % L1), Nat.mod_mod]
        have h2' : (p1.2.val + L1 - (y.val - dx)) % L1 = (p1.2.val + (L1 - (y.val - dx)) % L1) % L1 := by
          have : p1.2.val + L1 - (y.val - dx) = p1.2.val + (L1 - (y.val - dx)) := by omega
          rw [this, Nat.add_mod, Nat.add_mod p1.2.val (_ % L1), Nat.mod_mod]
        rw [h1', h2'] at hv
        have he := hmod_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hv
        have hm1 : (L1 - (x.val - dx)) % L1 = if x.val = dx then 0 else L1 - (x.val - dx) := by
          split_ifs with h1
          · have : L1 - (x.val - dx) = L1 := by omega
            rw [this, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (L1 - (y.val - dx)) % L1 = if y.val = dx then 0 else L1 - (y.val - dx) := by
          split_ifs with h1
          · have : L1 - (y.val - dx) = L1 := by omega
            rw [this, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2] at he; split_ifs at he <;> exact Fin.ext (by omega)
    · intro i j h; dsimp only [u, v] at h; split_ifs at h <;> cases h
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hlt : i.val < dx
      · rw [dif_pos (by omega), dif_pos hlt]; exact h2a ⟨p2.1.val + i.val, by omega⟩
      · by_cases heq : i.val = dx
        · rw [dif_pos (by omega), dif_neg hlt]
          have h1' : (⟨L1 + (p2.1.val + i.val), by omega⟩ : Fin (L1 + L2)) = ⟨L1 + p1.1.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2' : (⟨(p1.2.val + L1 - (i.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + L1 - (i.val - dx)) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨p1.2.val, by omega⟩ := by
            apply Fin.ext; dsimp; rw [heq, Nat.sub_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hp1r]
          rw [h1', h2']; exact hed1
        · rw [dif_neg (by omega), dif_neg hlt]
          have hstep := h1b ⟨(p1.2.val + L1 - (i.val - dx)) % L1, Nat.mod_lt _ (by omega)⟩
          have h1' : (⟨((p1.2.val + L1 - (i.val - dx)) % L1 + 1) % L1, by have := Nat.mod_lt ((p1.2.val + L1 - (i.val - dx)) % L1 + 1) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨(p1.2.val + L1 + 1 - (i.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + L1 + 1 - (i.val - dx)) (by omega : 0 < L1); omega⟩ := by
            apply Fin.ext; dsimp
            rw [Nat.add_mod (_ % L1) 1 L1, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          rw [h1'] at hstep; exact hstep.symm
    · intro i; dsimp only [u, v]; have hi := i.isLt
      by_cases hlast : i.val + 1 = k
      · have hmod0 : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod0]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have h1' : (⟨(p1.2.val + L1 - (i.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + L1 - (i.val - dx)) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
            ⟨p2.2.val, by omega⟩ := by
          apply Fin.ext; dsimp
          have : p1.2.val + L1 - (i.val - dx) = p2.2.val := by omega
          rw [this, Nat.mod_eq_of_lt hp2r]
        have h2' : (⟨L1 + (p2.1.val + 0), by omega⟩ : Fin (L1 + L2)) = ⟨L1 + p2.1.val, by omega⟩ :=
          Fin.ext (by simp)
        rw [h1', h2']; exact hed2.symm
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        by_cases hlt : i.val < dx
        · rw [dif_pos hlt, dif_pos (by omega)]
          have hstep := h2b ⟨p2.1.val + i.val, by omega⟩
          have h1' : (⟨L1 + (p2.1.val + i.val + 1) % L2, by have := Nat.mod_lt (p2.1.val + i.val + 1) (by omega : 0 < L2); omega⟩ : Fin (L1 + L2)) =
              ⟨L1 + (p2.1.val + (i.val + 1)), by omega⟩ := by
            apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [h1'] at hstep; exact hstep
        · rw [dif_neg hlt, dif_neg (by omega)]
          have h1' : (⟨(p1.2.val + L1 + 1 - (i.val + 1 - dx)) % L1, by have := Nat.mod_lt (p1.2.val + L1 + 1 - (i.val + 1 - dx)) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨(p1.2.val + L1 - (i.val - dx)) % L1, by have := Nat.mod_lt (p1.2.val + L1 - (i.val - dx)) (by omega : 0 < L1); omega⟩ := by
            apply Fin.ext; dsimp; congr 1; omega
          rw [h1']; exact (h1a ⟨(p1.2.val + L1 - (i.val - dx)) % L1, Nat.mod_lt _ (by omega)⟩).symm

/-- Part (c): 2-Row Universal Cross-Cycle Bound `e(C_1, C_2)` combining both directions via side-swap! -/
theorem two_row_cross_cycle_bound (m d1 d2 : ℕ) (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (G : SimpleGraph (Fin (m + d1 + (m + d2)) ⊕ Fin (m + d1 + (m + d2))))
    (_hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h1a : ∀ i : Fin (m + d1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (h2a : ∀ i : Fin (m + d2), G.Adj (Sum.inl ⟨m + d1 + i.val, by omega⟩) (Sum.inr ⟨m + d1 + i.val, by omega⟩))
    (h2b : ∀ i : Fin (m + d2), G.Adj (Sum.inr ⟨m + d1 + i.val, by omega⟩)
      (Sum.inl ⟨m + d1 + (i.val + 1) % (m + d2), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d2); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ G)) :
    (Finset.univ.filter fun p : Fin (m + d1 + (m + d2)) × Fin (m + d1 + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      (m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * (m + d1 + (m + d2)) := by
  let L1 := m + d1; let L2 := m + d2
  -- Direction 1: `A(C_2) -> Y(C_1)`
  have hdir1 := cross_dir_bound hm hd1 hd12 G h1a h1b h2a h2b hno
  -- Direction 2: swap Left/Right and reverse cycle indices (`i |-> L1 - 1 - i` on `C_1`, `L2 - 1 - i` on `C_2`)!
  let revIdx : Fin (L1 + L2) → Fin (L1 + L2) := fun x =>
    if h : x.val < L1 then ⟨L1 - 1 - x.val, by omega⟩
    else ⟨L1 + (L2 - 1 - (x.val - L1)), by have := x.isLt; omega⟩
  have hrev_inv : ∀ x, revIdx (revIdx x) = x := by
    intro x; have hx := x.isLt; dsimp only [revIdx]
    split_ifs with h1 h2 h2'
    · exact Fin.ext (by dsimp; omega)
    · dsimp at h2; omega
    · dsimp at h2'; omega
    · exact Fin.ext (by dsimp; omega)
  have hrev_inj : Function.Injective revIdx := Function.LeftInverse.injective hrev_inv
  let swapEmb : Fin (L1 + L2) ⊕ Fin (L1 + L2) → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun
    | Sum.inl x => Sum.inr (revIdx x)
    | Sum.inr y => Sum.inl (revIdx y)
  have hswap_inj : Function.Injective swapEmb := by
    intro u v h; cases u <;> cases v <;> simp [swapEmb] at h
    · exact congrArg Sum.inl (hrev_inj h)
    · exact congrArg Sum.inr (hrev_inj h)
  let G' : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)) := G.comap swapEmb
  have hno' : ∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G') := fun k hk1 hk2 ⟨c⟩ =>
    hno k hk1 hk2 ⟨⟨⟨swapEmb ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hswap_inj.comp c.injective⟩⟩
  have h1a' : ∀ i : Fin L1, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩) := by
    intro i; change G.Adj (Sum.inr (revIdx ⟨i.val, by omega⟩)) (Sum.inl (revIdx ⟨i.val, by omega⟩))
    dsimp only [revIdx]; rw [dif_pos i.isLt]
    exact (h1a ⟨L1 - 1 - i.val, by omega⟩).symm
  have h1b' : ∀ i : Fin L1, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩) := by
    intro i; have hi := i.isLt
    change G.Adj (Sum.inl (revIdx ⟨i.val, by omega⟩))
      (Sum.inr (revIdx ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩))
    dsimp only [revIdx]; rw [dif_pos hi, dif_pos (Nat.mod_lt _ (by omega))]
    have hstep := h1b ⟨L1 - 1 - (i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩
    convert hstep.symm using 2
    apply Fin.ext; dsimp
    by_cases hlast : i.val + 1 = L1
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L1)]
      have : L1 - 1 - (i.val + 1) + 1 = L1 - 1 - i.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have h2a' : ∀ i : Fin L2, G'.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩) := by
    intro i; change G.Adj (Sum.inr (revIdx ⟨L1 + i.val, by omega⟩)) (Sum.inl (revIdx ⟨L1 + i.val, by omega⟩))
    dsimp only [revIdx]; rw [dif_neg (by omega)]
    convert (h2a ⟨L2 - 1 - i.val, by omega⟩).symm using 2 <;> (apply Fin.ext; dsimp; omega)
  have h2b' : ∀ i : Fin L2, G'.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
      (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩) := by
    intro i; have hi := i.isLt
    change G.Adj (Sum.inl (revIdx ⟨L1 + i.val, by omega⟩))
      (Sum.inr (revIdx ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩))
    dsimp only [revIdx]; rw [dif_neg (by omega), dif_neg (by omega)]
    have hstep := h2b ⟨L2 - 1 - (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩
    convert hstep.symm using 2
    · apply Fin.ext; dsimp
      by_cases hlast : i.val + 1 = L2
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L2)]
        have : L2 - 1 - (i.val + 1) + 1 = L2 - 1 - i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    · apply Fin.ext; dsimp; omega
  have hdir2 := cross_dir_bound hm hd1 hd12 G' h1a' h1b' h2a' h2b' hno'
  let Eall := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
      G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E_12 := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    p.1.val < L1 ∧ L1 ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E_21 := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    L1 ≤ p.1.val ∧ p.2.val < L1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsub : Eall ⊆ E_12 ∪ E_21 := by
    intro p hp; simp only [Eall, E_12, E_21, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, h2, hp.2⟩
    · right; exact ⟨h1, h2, hp.2⟩
  have hE21_le : E_21.card ≤ (Finset.univ.filter fun p : Fin L2 × Fin L1 =>
      G.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        if h : L1 ≤ p.1.val ∧ p.2.val < L1 then (⟨p.1.val - L1, by have := p.1.isLt; omega⟩, ⟨p.2.val, h.2⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hc : L1 ≤ p.1.val ∧ p.2.val < L1 := ⟨hp.2.1, hp.2.2.1⟩
      simp only [dif_pos hc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hp.2.2.2 using 2
      apply Fin.ext; dsimp; omega
    · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hc1 : L1 ≤ p1.1.val ∧ p1.2.val < L1 := ⟨hp1.2.1, hp1.2.2.1⟩
      have hc2 : L1 ≤ p2.1.val ∧ p2.2.val < L1 := ⟨hp2.2.1, hp2.2.2.1⟩
      simp only [dif_pos hc1, dif_pos hc2, Prod.mk.injEq] at heq
      have h1 := Fin.mk.inj heq.1; have h2 := Fin.mk.inj heq.2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
  have hE12_le : E_12.card ≤ (Finset.univ.filter fun p : Fin L2 × Fin L1 =>
      G'.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        if h : p.1.val < L1 ∧ L1 ≤ p.2.val then
          (⟨L2 - 1 - (p.2.val - L1), by have := p.2.isLt; omega⟩, ⟨L1 - 1 - p.1.val, by omega⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hc : p.1.val < L1 ∧ L1 ≤ p.2.val := ⟨hp.2.1, hp.2.2.1⟩
      simp only [dif_pos hc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change G.Adj (Sum.inr (revIdx ⟨L1 + (L2 - 1 - (p.2.val - L1)), by have := p.2.isLt; omega⟩))
        (Sum.inl (revIdx ⟨L1 - 1 - p.1.val, by omega⟩))
      dsimp only [revIdx]; rw [dif_neg (by omega), dif_pos (by omega)]
      convert hp.2.2.2.symm using 2
      · apply Fin.ext; dsimp; have := p.2.isLt; omega
      · apply Fin.ext; dsimp; omega
    · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hc1 : p1.1.val < L1 ∧ L1 ≤ p1.2.val := ⟨hp1.2.1, hp1.2.2.1⟩
      have hc2 : p2.1.val < L1 ∧ L1 ≤ p2.2.val := ⟨hp2.2.1, hp2.2.2.1⟩
      simp only [dif_pos hc1, dif_pos hc2, Prod.mk.injEq] at heq
      have h1 := Fin.mk.inj heq.1; have h2 := Fin.mk.inj heq.2
      have := p1.2.isLt; have := p2.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h21 : 2 * E_21.card ≤ (m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * (m + d1 + (m + d2)) :=
    le_trans (Nat.mul_le_mul_left 2 hE21_le) hdir1
  have h12 : 2 * E_12.card ≤ (m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * (m + d1 + (m + d2)) :=
    le_trans (Nat.mul_le_mul_left 2 hE12_le) hdir2
  change Eall.card ≤ _; omega

end Erdos556EvenH4H4H1

end

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  ⟨fun m d hm hd G hbip h1 h2 hno => Erdos556EvenH4H4H1.single_cycle_1shift_bound m d hm hd G hbip h1 h2 hno,
   fun m d hm hd S hforb => Erdos556EvenH4H4H1.cyclic_forb_card_le m d hm hd S hforb,
   fun m d1 d2 hm hd1 hd12 G hbip h1a h1b h2a h2b hno =>
     Erdos556EvenH4H4H1.two_row_cross_cycle_bound m d1 d2 hm hd1 hd12 G hbip h1a h1b h2a h2b hno⟩
