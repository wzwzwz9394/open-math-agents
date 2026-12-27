import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H3.R1.H2`

Elementary proof of the shortest-cycle chord and external-degree bounds (`d >= 8`, `m >= 5`):
* Unpack `C_{2(m + d)} ⊑ G` into alternating injective maps `x : Fin L -> Fin a`,
  `y : Fin L -> Fin b` (`L = m + d`).
* Single-chord and double-chord cycle constructions forbid chord steps outside `[d + 1, m - 2]`
  and forbid two chords of the same step at circular distance `< (d + 3) / 2`.
* External-vertex 2-neighbour cycle constructions forbid circular distances in
  `[2, d + 1] ∪ [m - 1, L - 2]`.
* Window double-counting on `Fin L` yields both `5 * e(C) <= max (10 * L) (m^2 + 8m)` and
  `11 * e(C, R) <= ((a - L) + (b - L)) * (2m + 16)`.
-/

section

open SimpleGraph
open scoped Classical

namespace Erdos556EvenH3H2

lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x y : Fin n)
    (h : (y - x).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact eq_add_of_sub_eq' h1

/-- Build `cycleGraph (2 * k) ⊑ G` from alternating injective maps `X : Fin k -> Fin a`
and `Y : Fin k -> Fin b` with cyclic adjacency. -/
lemma bipCycle_of_fin {a b k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (X : Fin k → Fin a) (Y : Fin k → Fin b)
    (hX : Function.Injective X) (hY : Function.Injective Y)
    (hXY : ∀ t : Fin k, G.Adj (Sum.inl (X t)) (Sum.inr (Y t)))
    (hYX : ∀ t : Fin k, G.Adj (Sum.inr (Y t)) (Sum.inl (X (t + 1)))) :
    cycleGraph (2 * k) ⊑ G := by
  letI : NeZero (2 * k) := ⟨by omega⟩
  letI : NeZero k := ⟨by omega⟩
  let g : Fin (2 * k) → Fin a ⊕ Fin b := fun t =>
    if t.val % 2 = 0 then Sum.inl (X ⟨t.val / 2, by omega⟩)
    else Sum.inr (Y ⟨t.val / 2, by omega⟩)
  have hginj : Function.Injective g := by
    intro u v huv
    dsimp only [g] at huv
    by_cases hu : u.val % 2 = 0 <;> by_cases hv : v.val % 2 = 0
    · simp only [hu, hv, ↓reduceIte] at huv
      injection huv with h1
      have h2 : u.val / 2 = v.val / 2 := congrArg Fin.val (hX h1)
      exact Fin.ext (by omega)
    · simp only [hu, hv, ↓reduceIte] at huv
      cases huv
    · simp only [hu, hv, ↓reduceIte] at huv
      cases huv
    · simp only [hu, hv, ↓reduceIte] at huv
      injection huv with h1
      have h2 : u.val / 2 = v.val / 2 := congrArg Fin.val (hY h1)
      exact Fin.ext (by omega)
  have hstep : ∀ t : Fin (2 * k), G.Adj (g t) (g (t + 1)) := by
    intro t
    have ht := t.isLt
    have ht1 := fin_val_add_one (by omega : 2 ≤ 2 * k) t
    dsimp only [g]
    by_cases hpar : t.val % 2 = 0
    · have hlt : t.val + 1 < 2 * k := by omega
      rw [if_pos hlt] at ht1
      have hpar1 : (t + 1).val % 2 ≠ 0 := by omega
      rw [if_pos hpar, if_neg hpar1]
      have hdiv : (⟨(t + 1).val / 2, by omega⟩ : Fin k) = ⟨t.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hdiv]
      exact hXY ⟨t.val / 2, by omega⟩
    · rw [if_neg hpar]
      by_cases hlt : t.val + 1 < 2 * k
      · rw [if_pos hlt] at ht1
        have hpar1 : (t + 1).val % 2 = 0 := by omega
        rw [if_pos hpar1]
        have hsucc : (⟨(t + 1).val / 2, by omega⟩ : Fin k) =
            (⟨t.val / 2, by omega⟩ : Fin k) + 1 := by
          apply Fin.ext
          rw [fin_val_add_one hk]
          have : t.val / 2 + 1 < k := by omega
          simp only [this, ↓reduceIte]
          omega
        rw [hsucc]
        exact hYX ⟨t.val / 2, by omega⟩
      · rw [if_neg hlt] at ht1
        have hpar1 : (t + 1).val % 2 = 0 := by omega
        rw [if_pos hpar1]
        have hsucc : (⟨(t + 1).val / 2, by omega⟩ : Fin k) =
            (⟨t.val / 2, by omega⟩ : Fin k) + 1 := by
          apply Fin.ext
          rw [fin_val_add_one hk]
          have : ¬ (t.val / 2 + 1 < k) := by omega
          simp only [this, ↓reduceIte]
          omega
        rw [hsucc]
        exact hYX ⟨t.val / 2, by omega⟩
  refine ⟨⟨⟨g, ?_⟩, hginj⟩⟩
  intro u v huv
  have hcases : (u - v).val = 1 ∨ (v - u).val = 1 :=
    SimpleGraph.cycleGraph_adj'.mp huv
  rcases hcases with h | h
  · have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) v u h
    rw [hu]
    exact (hstep v).symm
  · have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) u v h
    rw [hv]
    exact hstep u

/-- Unpack `cycleGraph (2 * L) ⊑ G` for bipartite `G` into alternating injective maps
`x : Fin L -> Fin a` and `y : Fin L -> Fin b`. -/
lemma unpack_bipCycle {a b L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hcyc : cycleGraph (2 * L) ⊑ G) :
    ∃ (x : Fin L → Fin a) (y : Fin L → Fin b),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i : Fin L, G.Adj (Sum.inl (x i)) (Sum.inr (y i))) ∧
      (∀ i : Fin L, G.Adj (Sum.inr (y i)) (Sum.inl (x (i + 1)))) := by
  letI : NeZero (2 * L) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  obtain ⟨copy⟩ := hcyc
  have hstep0 : ∀ t : Fin (2 * L), G.Adj (copy t) (copy (t + 1)) := by
    intro t
    apply copy.toHom.map_rel
    rw [SimpleGraph.cycleGraph_adj']
    right
    have : t + 1 - t = 1 := by abel
    rw [this, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * L)]
  have hshift : ∃ f : Fin (2 * L) → Fin a ⊕ Fin b,
      Function.Injective f ∧ (∀ t : Fin (2 * L), G.Adj (f t) (f (t + 1))) ∧ (f 0).isLeft := by
    by_cases h0 : (copy 0).isLeft
    · exact ⟨copy, copy.injective, hstep0, h0⟩
    · refine ⟨fun t => copy (t + 1), ?_, ?_, ?_⟩
      · intro u v huv
        have h := copy.injective huv
        exact add_right_cancel h
      · intro t
        exact hstep0 (t + 1)
      · have hadj := hstep0 0
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact (h0 hl).elim
        · simpa using hr
  obtain ⟨f, hfinj, hfstep, hf0⟩ := hshift
  have hpar : ∀ k : ℕ, (hk : k < 2 * L) →
      (k % 2 = 0 → (f ⟨k, hk⟩).isLeft) ∧ (k % 2 = 1 → (f ⟨k, hk⟩).isRight) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun _ => hf0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hk' : k < 2 * L := by omega
      have hprev := ih hk'
      have hsucc : (⟨k, hk'⟩ : Fin (2 * L)) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]
        simp [hk]
      have hadj := hfstep ⟨k, hk'⟩
      rw [hsucc] at hadj
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hr : (f ⟨k, hk'⟩).isRight := hprev.2 (by omega)
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
        · exact hl
      · have hl : (f ⟨k, hk'⟩).isLeft := hprev.1 (by omega)
        rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact hr
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
  have hx_ex : ∀ i : Fin L, ∃ a₀ : Fin a, f ⟨2 * i.val, by omega⟩ = Sum.inl a₀ := by
    intro i
    have hl := (hpar (2 * i.val) (by omega)).1 (by omega)
    cases hfv : f ⟨2 * i.val, by omega⟩ with
    | inl a₀ => exact ⟨a₀, rfl⟩
    | inr b₀ => simp [hfv] at hl
  have hy_ex : ∀ i : Fin L, ∃ b₀ : Fin b, f ⟨2 * i.val + 1, by omega⟩ = Sum.inr b₀ := by
    intro i
    have hr := (hpar (2 * i.val + 1) (by omega)).2 (by omega)
    cases hfv : f ⟨2 * i.val + 1, by omega⟩ with
    | inl a₀ => simp [hfv] at hr
    | inr b₀ => exact ⟨b₀, rfl⟩
  let x : Fin L → Fin a := fun i => Classical.choose (hx_ex i)
  let y : Fin L → Fin b := fun i => Classical.choose (hy_ex i)
  have hx_eq : ∀ i : Fin L, f ⟨2 * i.val, by omega⟩ = Sum.inl (x i) :=
    fun i => Classical.choose_spec (hx_ex i)
  have hy_eq : ∀ i : Fin L, f ⟨2 * i.val + 1, by omega⟩ = Sum.inr (y i) :=
    fun i => Classical.choose_spec (hy_ex i)
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : f ⟨2 * i.val, by omega⟩ = f ⟨2 * j.val, by omega⟩ := by
      rw [hx_eq i, hx_eq j, hij]
    have h2 : 2 * i.val = 2 * j.val := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i j hij
    have h1 : f ⟨2 * i.val + 1, by omega⟩ = f ⟨2 * j.val + 1, by omega⟩ := by
      rw [hy_eq i, hy_eq j, hij]
    have h2 : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i
    have hadj := hfstep ⟨2 * i.val, by omega⟩
    have hsucc : (⟨2 * i.val, by omega⟩ : Fin (2 * L)) + 1 = ⟨2 * i.val + 1, by omega⟩ := by
      apply Fin.ext
      rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]
      have : 2 * i.val + 1 < 2 * L := by omega
      simp [this]
    rw [hsucc, hx_eq i, hy_eq i] at hadj
    exact hadj
  · intro i
    have hi1 : (i + 1).val < L := (i + 1).isLt
    have hadj := hfstep ⟨2 * i.val + 1, by omega⟩
    have hsucc : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * L)) + 1 =
        ⟨2 * (i + 1).val, by omega⟩ := by
      apply Fin.ext
      dsimp only
      rw [fin_val_add_one (by omega : 2 ≤ 2 * L), fin_val_add_one hL]
      dsimp only
      split_ifs <;> omega
    rw [hsucc, hy_eq i, hx_eq (i + 1)] at hadj
    exact hadj

/-- Generic circular window double-counting lemma on `Fin L`:
if every window of length `w` (`1 <= w <= L`) contains at most `c` elements of `S`,
then `w * S.card <= c * L`. -/
lemma window_double_count {L : ℕ} [NeZero L] (w c : ℕ) (hw : w ≤ L)
    (S : Finset (Fin L))
    (hwin : ∀ i : Fin L,
      (Finset.univ.filter fun j : Fin w => (i + Fin.castLE hw j) ∈ S).card ≤ c) :
    w * S.card ≤ c * L := by
  have hsum_le : ∑ i : Fin L,
      (Finset.univ.filter fun j : Fin w => (i + Fin.castLE hw j) ∈ S).card ≤ c * L := by
    calc ∑ i : Fin L,
          (Finset.univ.filter fun j : Fin w => (i + Fin.castLE hw j) ∈ S).card
        ≤ ∑ _i : Fin L, c := Finset.sum_le_sum (fun i _ => hwin i)
      _ = c * L := by simp [Nat.mul_comm]
  have hsum_eq : ∑ i : Fin L,
      (Finset.univ.filter fun j : Fin w => (i + Fin.castLE hw j) ∈ S).card =
      w * S.card := by
    have h1 : ∀ i : Fin L,
        (Finset.univ.filter fun j : Fin w => (i + Fin.castLE hw j) ∈ S).card =
        ∑ j : Fin w, if (i + Fin.castLE hw j) ∈ S then 1 else 0 := by
      intro i
      rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin w,
        (∑ i : Fin L, if (i + Fin.castLE hw j) ∈ S then 1 else 0) = S.card := by
      intro j
      let a : Fin L := Fin.castLE hw j
      have hbij : ∑ i : Fin L, (if (i + a) ∈ S then 1 else 0) =
          ∑ i : Fin L, (if i ∈ S then 1 else 0) := by
        refine Finset.sum_bij (fun i _ => i + a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ _ i₂ _ h
          exact add_right_cancel h
        · intro y _
          exact ⟨y - a, Finset.mem_univ _, sub_add_cancel y a⟩
        · intro _ _
          rfl
      rw [hbij, ← Finset.card_filter]
      congr 1
      ext i
      simp
    simp_rw [h2]
    simp
  omega

/-- Helper: adding a natural offset `t < L` to `i : Fin L` is injective in `t`. -/
lemma fin_add_nat_inj {L : ℕ} [NeZero L] (i : Fin L) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < L) (ht₂ : t₂ < L)
    (heq : i + (⟨t₁, ht₁⟩ : Fin L) = i + (⟨t₂, ht₂⟩ : Fin L)) : t₁ = t₂ := by
  have h := add_left_cancel heq
  exact congrArg Fin.val h

/-- Single-chord forbidden gaps: if `x i ~ y (i + g)` with `1 <= g.val <= L - 2`,
then `d + 1 <= g.val <= m - 2`. -/
lemma single_chord_gap {a b m d : ℕ} [NeZero (m + d)] (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (x : Fin (m + d) → Fin a) (y : Fin (m + d) → Fin b)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy0 : ∀ i : Fin (m + d), G.Adj (Sum.inl (x i)) (Sum.inr (y i)))
    (hyx1 : ∀ i : Fin (m + d), G.Adj (Sum.inr (y i)) (Sum.inl (x (i + 1))))
    (i g : Fin (m + d)) (hg1 : 1 ≤ g.val) (hg2 : g.val ≤ m + d - 2)
    (hchord : G.Adj (Sum.inl (x i)) (Sum.inr (y (i + g)))) :
    d + 1 ≤ g.val ∧ g.val ≤ m - 2 := by
  let L := m + d
  letI : NeZero (m + d) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  have hL : 6 ≤ L := by omega
  constructor
  · -- Cycle 2 of length 2 * (L - g.val)
    by_contra hlt
    have hkl : m ≤ L - g.val ∧ L - g.val < L := by omega
    letI : NeZero (L - g.val) := ⟨by omega⟩
    let X : Fin (L - g.val) → Fin a := fun t =>
      if t.val = 0 then x i else x (i + g + ⟨t.val, by omega⟩)
    let Y : Fin (L - g.val) → Fin b := fun t =>
      y (i + g + ⟨t.val, by omega⟩)
    have hXinj : Function.Injective X := by
      intro u v huv
      dsimp only [X] at huv
      split_ifs at huv with hu hv hv
      · exact Fin.ext (by omega)
      · have h1 := hx huv
        have h2 : i + (⟨0, by omega⟩ : Fin L) = i + ⟨g.val + v.val, by omega⟩ := by
          convert h1 using 1
          · simp
          · rw [add_assoc]
            congr 1
            apply Fin.ext
            simp only [Fin.val_add]
            rw [Nat.mod_eq_of_lt (by omega : g.val + v.val < L)]
        have h3 := fin_add_nat_inj i (by omega) (by omega) h2
        omega
      · have h1 := hx huv
        have h2 : i + ⟨g.val + u.val, by omega⟩ = i + (⟨0, by omega⟩ : Fin L) := by
          convert h1 using 1
          · rw [add_assoc]
            congr 1
            apply Fin.ext
            simp only [Fin.val_add]
            rw [Nat.mod_eq_of_lt (by omega : g.val + u.val < L)]
          · simp
        have h3 := fin_add_nat_inj i (by omega) (by omega) h2
        omega
      · have h1 := hx huv
        exact Fin.ext (fin_add_nat_inj (i + g) (by omega) (by omega) h1)
    have hYinj : Function.Injective Y := by
      intro u v huv
      exact Fin.ext (fin_add_nat_inj (i + g) (by omega) (by omega) (hy huv))
    have hXY : ∀ t : Fin (L - g.val), G.Adj (Sum.inl (X t)) (Sum.inr (Y t)) := by
      intro t
      dsimp only [X, Y]
      split_ifs with ht
      · have h0 : (⟨t.val, by omega⟩ : Fin L) = 0 := Fin.ext ht
        rw [h0, add_zero]
        exact hchord
      · exact hxy0 _
    have hYX : ∀ t : Fin (L - g.val), G.Adj (Sum.inr (Y t)) (Sum.inl (X (t + 1))) := by
      intro t
      dsimp only [X, Y]
      have ht1 := fin_val_add_one (by omega : 2 ≤ L - g.val) t
      split_ifs with h0
      · have hwrap : i + g + (⟨t.val, by omega⟩ : Fin L) + 1 = i := by
          have htval : t.val + 1 = L - g.val := by
            split_ifs at ht1 with hlt' <;> omega
          have hsum : g + (⟨t.val, by omega⟩ : Fin L) + 1 = 0 := by
            apply Fin.ext
            rw [fin_val_add_one (by omega : 2 ≤ L)]
            have hgv : (g + (⟨t.val, by omega⟩ : Fin L)).val = L - 1 := by
              rw [Fin.val_add]
              dsimp only
              rw [Nat.mod_eq_of_lt (by omega : g.val + t.val < L)]
              omega
            rw [hgv, if_neg (by omega)]
            rfl
          calc i + g + ⟨t.val, by omega⟩ + 1
              = i + (g + ⟨t.val, by omega⟩ + 1) := by abel
            _ = i := by rw [hsum, add_zero]
        have hstep := hyx1 (i + g + ⟨t.val, by omega⟩)
        rw [hwrap] at hstep
        exact hstep
      · have htval : (t + 1).val = t.val + 1 := by
          split_ifs at ht1 with hlt' <;> omega
        have heq : i + g + (⟨(t + 1).val, by omega⟩ : Fin L) =
            i + g + ⟨t.val, by omega⟩ + 1 := by
          rw [add_assoc (i + g)]
          congr 1
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ L)]
          have : t.val + 1 < L := by omega
          simp [this, htval]
        rw [heq]
        exact hyx1 _
    exact hno (L - g.val) hkl.1 hkl.2 (bipCycle_of_fin (by omega) G X Y hXinj hYinj hXY hYX)
  · -- Cycle 1 of length 2 * (g.val + 1)
    by_contra hgt
    have hkl : m ≤ g.val + 1 ∧ g.val + 1 < L := by omega
    letI : NeZero (g.val + 1) := ⟨by omega⟩
    let X : Fin (g.val + 1) → Fin a := fun t => x (i + ⟨t.val, by omega⟩)
    let Y : Fin (g.val + 1) → Fin b := fun t => y (i + ⟨t.val, by omega⟩)
    have hXinj : Function.Injective X := fun u v huv =>
      Fin.ext (fin_add_nat_inj i (by omega) (by omega) (hx huv))
    have hYinj : Function.Injective Y := fun u v huv =>
      Fin.ext (fin_add_nat_inj i (by omega) (by omega) (hy huv))
    have hXY : ∀ t : Fin (g.val + 1), G.Adj (Sum.inl (X t)) (Sum.inr (Y t)) :=
      fun t => hxy0 _
    have hYX : ∀ t : Fin (g.val + 1), G.Adj (Sum.inr (Y t)) (Sum.inl (X (t + 1))) := by
      intro t
      dsimp only [X, Y]
      have ht1 := fin_val_add_one (by omega : 2 ≤ g.val + 1) t
      by_cases hlt' : t.val + 1 < g.val + 1
      · rw [if_pos hlt'] at ht1
        have heq : i + (⟨(t + 1).val, by omega⟩ : Fin L) = i + ⟨t.val, by omega⟩ + 1 := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ L)]
          have : t.val + 1 < L := by omega
          simp [this, ht1]
        rw [heq]
        exact hyx1 _
      · rw [if_neg hlt'] at ht1
        have htval : t.val = g.val := by omega
        have htg : (⟨t.val, by omega⟩ : Fin L) = g := Fin.ext htval
        have ht0 : (⟨(t + 1).val, by omega⟩ : Fin L) = 0 := Fin.ext ht1
        rw [htg, ht0, add_zero]
        exact hchord.symm
    exact hno (g.val + 1) hkl.1 hkl.2 (bipCycle_of_fin (by omega) G X Y hXinj hYinj hXY hYX)

/-- Double-chord exclusion: for `d + 1 <= g.val <= m - 2` and `1 <= k <= (d + 1) / 2`,
two chords `x i ~ y (i + g)` and `x (i + k) ~ y (i + k + g)` form a cycle of length
`2 * (m + d - 2 * k + 1)` in `[2m, 2L - 2]`, contradiction. -/
lemma double_chord_forb {a b m d : ℕ} [NeZero (m + d)] (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (x : Fin (m + d) → Fin a) (y : Fin (m + d) → Fin b)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy0 : ∀ i : Fin (m + d), G.Adj (Sum.inl (x i)) (Sum.inr (y i)))
    (hyx1 : ∀ i : Fin (m + d), G.Adj (Sum.inr (y i)) (Sum.inl (x (i + 1))))
    (i g : Fin (m + d)) (hg1 : d + 1 ≤ g.val) (hg2 : g.val ≤ m - 2)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ d + 1)
    (hc1 : G.Adj (Sum.inl (x i)) (Sum.inr (y (i + g))))
    (hc2 : G.Adj (Sum.inl (x (i + ⟨k, by omega⟩)))
      (Sum.inr (y (i + ⟨k, by omega⟩ + g)))) : False := by
  let L := m + d
  letI : NeZero (m + d) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  let L' := L - (2 * k - 1)
  have hL'_range : m ≤ L' ∧ L' < L := by omega
  have hL'_ge2 : 2 ≤ L' := by omega
  letI : NeZero L' := ⟨by omega⟩
  -- Explicit shifts in `[0, L - 1]` for X and Y
  let sx : Fin L' → ℕ := fun t =>
    if t.val = 0 then 0
    else if t.val ≤ g.val - k + 1 then g.val + 1 - t.val
    else t.val + 2 * k - 1
  let sy : Fin L' → ℕ := fun t =>
    if t.val ≤ g.val - k then g.val - t.val
    else if t.val = g.val - k + 1 then k + g.val
    else t.val + 2 * k - 1
  have hsx_lt : ∀ t : Fin L', sx t < L := by
    intro t
    have ht := t.isLt
    dsimp only [sx]
    split_ifs <;> omega
  have hsy_lt : ∀ t : Fin L', sy t < L := by
    intro t
    have ht := t.isLt
    dsimp only [sy]
    split_ifs <;> omega
  have hsx_inj : Function.Injective sx := by
    intro u v huv
    have hu := u.isLt; have hv := v.isLt
    dsimp only [sx] at huv
    split_ifs at huv <;> apply Fin.ext <;> omega
  have hsy_inj : Function.Injective sy := by
    intro u v huv
    have hu := u.isLt; have hv := v.isLt
    dsimp only [sy] at huv
    split_ifs at huv <;> apply Fin.ext <;> omega
  let X : Fin L' → Fin a := fun t => x (i + ⟨sx t, hsx_lt t⟩)
  let Y : Fin L' → Fin b := fun t => y (i + ⟨sy t, hsy_lt t⟩)
  have hXinj : Function.Injective X := fun u v huv =>
    hsx_inj (fin_add_nat_inj i (hsx_lt u) (hsx_lt v) (hx huv))
  have hYinj : Function.Injective Y := fun u v huv =>
    hsy_inj (fin_add_nat_inj i (hsy_lt u) (hsy_lt v) (hy huv))
  have hXY : ∀ t : Fin L', G.Adj (Sum.inl (X t)) (Sum.inr (Y t)) := by
    intro t
    have ht := t.isLt
    dsimp only [X, Y]
    by_cases h0 : t.val = 0
    · have hsx0 : (⟨sx t, hsx_lt t⟩ : Fin L) = 0 := Fin.ext (by dsimp only [sx]; simp [h0])
      have hsy0 : (⟨sy t, hsy_lt t⟩ : Fin L) = g := Fin.ext (by
        dsimp only [sy]; rw [if_pos (by omega)]; omega)
      rw [hsx0, add_zero, hsy0]
      exact hc1
    · by_cases hmid : t.val ≤ g.val - k
      · have hstep : i + (⟨sy t, hsy_lt t⟩ : Fin L) + 1 = i + ⟨sx t, hsx_lt t⟩ := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          dsimp only
          rw [fin_val_add_one (by omega : 2 ≤ L)]
          have hsy1 : sy t + 1 < L := by dsimp only [sy]; rw [if_pos hmid]; omega
          dsimp only
          rw [if_pos hsy1]
          dsimp only [sx, sy]
          have hle1 : t.val ≤ g.val - k + 1 := by omega
          simp only [h0, ↓reduceIte, hle1, hmid]
          omega
        have h := (hyx1 (i + ⟨sy t, hsy_lt t⟩)).symm
        rw [hstep] at h
        exact h
      · by_cases hturn : t.val = g.val - k + 1
        · have hsxt : (⟨sx t, hsx_lt t⟩ : Fin L) = ⟨k, by omega⟩ := Fin.ext (by
            dsimp only [sx]; rw [if_neg h0, if_pos (by omega)]; omega)
          have hsyt : i + (⟨sy t, hsy_lt t⟩ : Fin L) = i + ⟨k, by omega⟩ + g := by
            rw [add_assoc]
            congr 1
            apply Fin.ext
            simp only [Fin.val_add]
            rw [Nat.mod_eq_of_lt (by omega : k + g.val < L)]
            dsimp only [sy]
            rw [if_neg hmid, if_pos hturn]
          rw [hsxt, hsyt]
          exact hc2
        · have heq : (⟨sx t, hsx_lt t⟩ : Fin L) = ⟨sy t, hsy_lt t⟩ := Fin.ext (by
            dsimp only [sx, sy]
            rw [if_neg h0, if_neg (by omega), if_neg hmid, if_neg hturn])
          rw [heq]
          exact hxy0 _
  have hYX : ∀ t : Fin L', G.Adj (Sum.inr (Y t)) (Sum.inl (X (t + 1))) := by
    intro t
    have ht := t.isLt
    have ht1 := fin_val_add_one hL'_ge2 t
    dsimp only [X, Y]
    by_cases hmid : t.val ≤ g.val - k
    · have hlt' : t.val + 1 < L' := by omega
      rw [if_pos hlt'] at ht1
      have heq : (⟨sy t, hsy_lt t⟩ : Fin L) = ⟨sx (t + 1), hsx_lt (t + 1)⟩ := Fin.ext (by
        dsimp only [sx, sy]
        rw [if_pos hmid, if_neg (by omega), if_pos (by omega)]
        omega)
      rw [heq]
      exact (hxy0 _).symm
    · by_cases hlast : t.val + 1 < L'
      · rw [if_pos hlast] at ht1
        have hstep : i + (⟨sy t, hsy_lt t⟩ : Fin L) + 1 = i + ⟨sx (t + 1), hsx_lt (t + 1)⟩ := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ L)]
          have hsyl : sy t + 1 < L := by
            dsimp only [sy]
            split_ifs <;> omega
          rw [if_pos hsyl]
          dsimp only [sx, sy]
          rw [if_neg hmid]
          split_ifs <;> omega
        have h := hyx1 (i + ⟨sy t, hsy_lt t⟩)
        rw [hstep] at h
        exact h
      · rw [if_neg hlast] at ht1
        have hsx0 : (⟨sx (t + 1), hsx_lt (t + 1)⟩ : Fin L) = 0 := Fin.ext (by
          dsimp only [sx]; rw [if_pos ht1]; rfl)
        have hwrap : i + (⟨sy t, hsy_lt t⟩ : Fin L) + 1 = i := by
          have hsy_val : sy t = L - 1 := by
            dsimp only [sy]
            rw [if_neg hmid, if_neg (by omega)]
            omega
          have h1 : (⟨sy t, hsy_lt t⟩ : Fin L) + 1 = 0 := by
            apply Fin.ext
            rw [fin_val_add_one (by omega : 2 ≤ L)]
            dsimp only
            rw [if_neg (by omega)]
            rfl
          rw [add_assoc, h1, add_zero]
        rw [hsx0, add_zero]
        have h := hyx1 (i + ⟨sy t, hsy_lt t⟩)
        rw [hwrap] at h
        exact h
  exact hno L' hL'_range.1 hL'_range.2 (bipCycle_of_fin hL'_ge2 G X Y hXinj hYinj hXY hYX)

/-- External-vertex forbidden gaps on `C`: if `u ∉ range x` is adjacent to `y i` and
`y (i + t)` (`1 <= t <= L - 1`), then `t ∉ [2, d + 1]` and `t ∉ [m - 1, L - 2]`. -/
lemma ext_forb_gap {a b m d : ℕ} [NeZero (m + d)] (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (x : Fin (m + d) → Fin a) (y : Fin (m + d) → Fin b)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy0 : ∀ i : Fin (m + d), G.Adj (Sum.inl (x i)) (Sum.inr (y i)))
    (hyx1 : ∀ i : Fin (m + d), G.Adj (Sum.inr (y i)) (Sum.inl (x (i + 1))))
    (u : Fin a) (hu : ∀ j : Fin (m + d), x j ≠ u)
    (i : Fin (m + d)) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ m + d - 1)
    (hadj1 : G.Adj (Sum.inl u) (Sum.inr (y i)))
    (hadj2 : G.Adj (Sum.inl u) (Sum.inr (y (i + ⟨t, by omega⟩)))) :
    ¬ (2 ≤ t ∧ t ≤ d + 1) ∧ ¬ (m - 1 ≤ t ∧ t ≤ m + d - 2) := by
  let L := m + d
  letI : NeZero (m + d) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  have hcyc_t : ∀ (i₀ : Fin L) (t₀ : ℕ) (_ht1 : 1 ≤ t₀) (ht2 : t₀ ≤ L - 1),
      G.Adj (Sum.inl u) (Sum.inr (y i₀)) →
      G.Adj (Sum.inl u) (Sum.inr (y (i₀ + ⟨t₀, by omega⟩))) →
      ¬ (m ≤ t₀ + 1 ∧ t₀ + 1 < L) := by
    intro i₀ t₀ h1 h2 ha1 ha2 ⟨hlo, hhi⟩
    letI : NeZero (t₀ + 1) := ⟨by omega⟩
    let X : Fin (t₀ + 1) → Fin a := fun s =>
      if s.val = 0 then u else x (i₀ + ⟨s.val, by omega⟩)
    let Y : Fin (t₀ + 1) → Fin b := fun s =>
      y (i₀ + ⟨s.val, by omega⟩)
    have hXinj : Function.Injective X := by
      intro p q hpq
      dsimp only [X] at hpq
      split_ifs at hpq with hp hq hq
      · exact Fin.ext (by omega)
      · exact (hu _ hpq.symm).elim
      · exact (hu _ hpq).elim
      · exact Fin.ext (fin_add_nat_inj i₀ (by omega) (by omega) (hx hpq))
    have hYinj : Function.Injective Y := fun p q hpq =>
      Fin.ext (fin_add_nat_inj i₀ (by omega) (by omega) (hy hpq))
    have hXY : ∀ s : Fin (t₀ + 1), G.Adj (Sum.inl (X s)) (Sum.inr (Y s)) := by
      intro s
      dsimp only [X, Y]
      split_ifs with hs
      · have h0 : (⟨s.val, by omega⟩ : Fin L) = 0 := Fin.ext hs
        rw [h0, add_zero]
        exact ha1
      · exact hxy0 _
    have hYX : ∀ s : Fin (t₀ + 1), G.Adj (Sum.inr (Y s)) (Sum.inl (X (s + 1))) := by
      intro s
      dsimp only [X, Y]
      have hs1 := fin_val_add_one (by omega : 2 ≤ t₀ + 1) s
      split_ifs with h0
      · have hsval : s.val = t₀ := by
          split_ifs at hs1 with hlt' <;> omega
        have hst : (⟨s.val, by omega⟩ : Fin L) = ⟨t₀, by omega⟩ := Fin.ext hsval
        rw [hst]
        exact ha2.symm
      · have hsval : (s + 1).val = s.val + 1 := by
          split_ifs at hs1 with hlt' <;> omega
        have heq : i₀ + (⟨(s + 1).val, by omega⟩ : Fin L) = i₀ + ⟨s.val, by omega⟩ + 1 := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ L)]
          have : s.val + 1 < L := by omega
          simp [this, hsval]
        rw [heq]
        exact hyx1 _
    exact hno (t₀ + 1) hlo hhi (bipCycle_of_fin (by omega) G X Y hXinj hYinj hXY hYX)
  constructor
  · rintro ⟨hlo, hhi⟩
    have hrev : i + (⟨t, by omega⟩ : Fin L) + ⟨L - t, by omega⟩ = i := by
      rw [add_assoc]
      have h0 : (⟨t, by omega⟩ : Fin L) + ⟨L - t, by omega⟩ = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_zero]
        have : t + (L - t) = L := by omega
        rw [this, Nat.mod_self]
      rw [h0, add_zero]
    exact hcyc_t (i + ⟨t, by omega⟩) (L - t) (by omega) (by omega) hadj2
      (by rw [hrev]; exact hadj1) ⟨by omega, by omega⟩
  · rintro ⟨hlo, hhi⟩
    exact hcyc_t i t ht1 ht2 hadj1 hadj2 ⟨by omega, by omega⟩

/-- Degree bound for a single external left vertex `u ∉ range x`: `11 * d_C(u) <= 2m + 16`. -/
lemma ext_deg_left {a b m d : ℕ} [NeZero (m + d)] (hm : 5 ≤ m) (hd : 8 ≤ d)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (x : Fin (m + d) → Fin a) (y : Fin (m + d) → Fin b)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy0 : ∀ i : Fin (m + d), G.Adj (Sum.inl (x i)) (Sum.inr (y i)))
    (hyx1 : ∀ i : Fin (m + d), G.Adj (Sum.inr (y i)) (Sum.inl (x (i + 1))))
    (u : Fin a) (hu : ∀ j : Fin (m + d), x j ≠ u) :
    11 * (Finset.univ.filter fun i : Fin (m + d) => G.Adj (Sum.inl u) (Sum.inr (y i))).card ≤
      2 * m + 16 := by
  let L := m + d
  letI : NeZero (m + d) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  let S := Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl u) (Sum.inr (y i))
  have hforb : ∀ i ∈ S, ∀ (t : ℕ) (_ht1 : 1 ≤ t) (ht2 : t ≤ L - 1),
      (i + ⟨t, by omega⟩ : Fin L) ∈ S →
      ¬ (2 ≤ t ∧ t ≤ d + 1) ∧ ¬ (m - 1 ≤ t ∧ t ≤ L - 2) := by
    intro i hi t ht1 ht2 hit
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hit
    exact ext_forb_gap hm (by omega) G hno x y hx hy hxy0 hyx1 u hu i t ht1 ht2 hi hit
  by_cases hbig : m - 3 ≤ d
  · -- For d >= m - 3, S.card <= 2
    have hcard : S.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hsub : (S.erase i₀).card ≥ 2 := by
        rw [Finset.card_erase_of_mem hi₀]
        omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase i₀).card)
      have hi₁S : i₁ ∈ S := Finset.mem_of_mem_erase hi₁
      have hi₂S : i₂ ∈ S := Finset.mem_of_mem_erase hi₂
      have hne1 : i₁ ≠ i₀ := Finset.ne_of_mem_erase hi₁
      have hne2 : i₂ ≠ i₀ := Finset.ne_of_mem_erase hi₂
      have hdiff_only : ∀ j ∈ S, j ≠ i₀ → (j - i₀).val = 1 ∨ (j - i₀).val = L - 1 := by
        intro j hj hne
        have htpos : 1 ≤ (j - i₀).val := by
          have : (j - i₀).val ≠ 0 := by
            intro h0
            have : j - i₀ = 0 := Fin.ext h0
            exact hne (sub_eq_zero.mp this)
          omega
        have htlt : (j - i₀).val ≤ L - 1 := by omega
        have hjeq : i₀ + ⟨(j - i₀).val, by omega⟩ = j := by
          have : (⟨(j - i₀).val, by omega⟩ : Fin L) = j - i₀ := Fin.ext rfl
          rw [this]
          abel
        have hf := hforb i₀ hi₀ (j - i₀).val htpos htlt (by rw [hjeq]; exact hj)
        omega
      rcases hdiff_only i₁ hi₁S hne1 with h1 | h1 <;>
        rcases hdiff_only i₂ hi₂S hne2 with h2 | h2
      · have hsubeq : i₁ - i₀ = i₂ - i₀ := Fin.ext (by omega)
        exact hne12 (by have h := congrArg (· + i₀) hsubeq; simpa using h)
      · have hstep2 : i₂ + ⟨2, by omega⟩ = i₁ := by
          have : i₁ - i₂ = ⟨2, by omega⟩ := by
            have hd1 : i₁ - i₀ = ⟨1, by omega⟩ := Fin.ext h1
            have hd2 : i₂ - i₀ = ⟨L - 1, by omega⟩ := Fin.ext h2
            have heq : i₁ - i₂ = (i₁ - i₀) - (i₂ - i₀) := by abel
            rw [heq, hd1, hd2]
            apply Fin.ext
            simp only [Fin.val_sub]
            have : (L - (L - 1) + 1) % L = 2 := by
              have : L - (L - 1) + 1 = 2 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega : 2 < L)]
            exact this
          calc i₂ + ⟨2, by omega⟩ = i₂ + (i₁ - i₂) := by rw [this]
            _ = i₁ := by abel
        have hf := hforb i₂ hi₂S 2 (by omega) (by omega) (by rw [hstep2]; exact hi₁S)
        exact hf.1 ⟨by omega, by omega⟩
      · have hstep2 : i₁ + ⟨2, by omega⟩ = i₂ := by
          have : i₂ - i₁ = ⟨2, by omega⟩ := by
            have hd1 : i₁ - i₀ = ⟨L - 1, by omega⟩ := Fin.ext h1
            have hd2 : i₂ - i₀ = ⟨1, by omega⟩ := Fin.ext h2
            have heq : i₂ - i₁ = (i₂ - i₀) - (i₁ - i₀) := by abel
            rw [heq, hd1, hd2]
            apply Fin.ext
            simp only [Fin.val_sub]
            have : (L - (L - 1) + 1) % L = 2 := by
              have : L - (L - 1) + 1 = 2 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega : 2 < L)]
            exact this
          calc i₁ + ⟨2, by omega⟩ = i₁ + (i₂ - i₁) := by rw [this]
            _ = i₂ := by abel
        have hf := hforb i₁ hi₁S 2 (by omega) (by omega) (by rw [hstep2]; exact hi₂S)
        exact hf.1 ⟨by omega, by omega⟩
      · have hsubeq : i₁ - i₀ = i₂ - i₀ := Fin.ext (by omega)
        exact hne12 (by have h := congrArg (· + i₀) hsubeq; simpa using h)
    change 11 * S.card ≤ 2 * m + 16
    omega
  · -- For 8 <= d <= m - 4, every window of size d + 3 has <= 2 elements of S
    have hsmall : d + 3 ≤ L := by omega
    have hwin : ∀ i : Fin L,
        (Finset.univ.filter fun j : Fin (d + 3) => (i + Fin.castLE hsmall j) ∈ S).card ≤ 2 := by
      intro i
      let W := Finset.univ.filter fun j : Fin (d + 3) => (i + Fin.castLE hsmall j) ∈ S
      by_contra hgt
      change ¬ W.card ≤ 2 at hgt
      have h3 : 3 ≤ W.card := by omega
      -- Pick 3 distinct elements in W and sort them: p < q < r
      obtain ⟨j1, hj1⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      have h2 : 1 < (W.erase j1).card := by rw [Finset.card_erase_of_mem hj1]; omega
      obtain ⟨j2, hj2, j3, hj3, hne23⟩ := Finset.one_lt_card.mp h2
      have hj2W : j2 ∈ W := Finset.mem_of_mem_erase hj2
      have hj3W : j3 ∈ W := Finset.mem_of_mem_erase hj3
      have hne12 : j1 ≠ j2 := (Finset.ne_of_mem_erase hj2).symm
      have hne13 : j1 ≠ j3 := (Finset.ne_of_mem_erase hj3).symm
      have hpair : ∀ a₁ a₂ : Fin (d + 3), a₁ ∈ W → a₂ ∈ W → a₁.val < a₂.val →
          a₂.val - a₁.val = 1 ∨ a₂.val - a₁.val = d + 2 := by
        intro a₁ a₂ ha₁ ha₂ hlt
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        have hstep : (i + Fin.castLE hsmall a₁ : Fin L) + ⟨a₂.val - a₁.val, by omega⟩ =
            i + Fin.castLE hsmall a₂ := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_castLE]
          rw [Nat.mod_eq_of_lt (by omega : a₁.val + (a₂.val - a₁.val) < L)]
          omega
        have hf := hforb (i + Fin.castLE hsmall a₁) ha₁ (a₂.val - a₁.val)
          (by omega) (by omega) (by rw [hstep]; exact ha₂)
        have ha1lt := a₁.isLt; have ha2lt := a₂.isLt
        omega
      have htriple : ∀ p q r : Fin (d + 3), p ∈ W → q ∈ W → r ∈ W →
          p.val < q.val → q.val < r.val → False := by
        intro p q r hp hq hr hpq hqr
        have h1 := hpair p q hp hq hpq
        have h2 := hpair q r hq hr hqr
        have h3 := hpair p r hp hr (by omega)
        have hplt := p.isLt; have hqlt := q.isLt; have hrlt := r.isLt
        omega
      have h12 : j1.val ≠ j2.val := fun h => hne12 (Fin.ext h)
      have h13 : j1.val ≠ j3.val := fun h => hne13 (Fin.ext h)
      have h23 : j2.val ≠ j3.val := fun h => hne23 (Fin.ext h)
      rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
        rcases lt_or_gt_of_ne h13 with h13' | h13' <;>
        rcases lt_or_gt_of_ne h23 with h23' | h23'
      · exact htriple j1 j2 j3 hj1 hj2W hj3W h12' h23'
      · exact htriple j1 j3 j2 hj1 hj3W hj2W h13' h23'
      · omega
      · exact htriple j3 j1 j2 hj3W hj1 hj2W h13' h12'
      · exact htriple j2 j1 j3 hj2W hj1 hj3W h12' h13'
      · omega
      · exact htriple j2 j3 j1 hj2W hj3W hj1 h23' h13'
      · exact htriple j3 j2 j1 hj3W hj2W hj1 h23' h12'
    have hwc := window_double_count (d + 3) 2 hsmall S hwin
    dsimp only [L] at hwc
    have hmul : 11 * S.card ≤ 2 * m + 16 := by nlinarith
    exact hmul

/-- Degree bound for a single external right vertex `v ∉ range y`: `11 * d_C(v) <= 2m + 16`. -/
lemma ext_deg_right {a b m d : ℕ} [NeZero (m + d)] (hm : 5 ≤ m) (hd : 8 ≤ d)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (x : Fin (m + d) → Fin a) (y : Fin (m + d) → Fin b)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy0 : ∀ i : Fin (m + d), G.Adj (Sum.inl (x i)) (Sum.inr (y i)))
    (hyx1 : ∀ i : Fin (m + d), G.Adj (Sum.inr (y i)) (Sum.inl (x (i + 1))))
    (v : Fin b) (hv : ∀ j : Fin (m + d), y j ≠ v) :
    11 * (Finset.univ.filter fun i : Fin (m + d) => G.Adj (Sum.inl (x i)) (Sum.inr v)).card ≤
      2 * m + 16 := by
  let L := m + d
  letI : NeZero L := ⟨by omega⟩
  let G' : SimpleGraph (Fin b ⊕ Fin a) :=
    { Adj := fun u w => G.Adj u.swap w.swap
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hG'_sub : G' ⊑ G :=
    ⟨⟨⟨Sum.swap, fun h => h⟩, (fun u v h => by cases u <;> cases v <;> cases h <;> rfl)⟩⟩
  have hno' : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G') :=
    fun k hlo hhi hc => hno k hlo hhi (hc.trans hG'_sub)
  let x' : Fin L → Fin b := fun i => y (-i)
  let y' : Fin L → Fin a := fun i => x (-i)
  have hx' : Function.Injective x' := fun i j h => neg_injective (hy h)
  have hy' : Function.Injective y' := fun i j h => neg_injective (hx h)
  have hxy0' : ∀ i : Fin L, G'.Adj (Sum.inl (x' i)) (Sum.inr (y' i)) := by
    intro i
    show G.Adj (Sum.inr (y (-i))) (Sum.inl (x (-i)))
    exact (hxy0 (-i)).symm
  have hyx1' : ∀ i : Fin L, G'.Adj (Sum.inr (y' i)) (Sum.inl (x' (i + 1))) := by
    intro i
    show G.Adj (Sum.inl (x (-i))) (Sum.inr (y (-(i + 1))))
    have hstep : -(i + 1) + 1 = -i := by abel
    have h := (hyx1 (-(i + 1))).symm
    rw [hstep] at h
    exact h
  have hv' : ∀ j : Fin L, x' j ≠ v := fun j => hv (-j)
  have hres := ext_deg_left hm hd G' hno' x' y' hx' hy' hxy0' hyx1' v hv'
  have hcard_eq :
      (Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl (x i)) (Sum.inr v)).card =
      (Finset.univ.filter fun i : Fin L => G'.Adj (Sum.inl v) (Sum.inr (y' i))).card := by
    refine Finset.card_bij (fun i _ => -i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      show G.Adj (Sum.inr v) (Sum.inl (x (- -i)))
      rw [neg_neg]
      exact hi.symm
    · intro i₁ _ i₂ _ h
      exact neg_injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨-j, ?_, neg_neg j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj.symm
  rw [hcard_eq]
  exact hres

end Erdos556EvenH3H2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro m a b d hm hd G hbip hno hcyc
  let L := m + d
  letI : NeZero (m + d) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  obtain ⟨x, y, hx, hy, hxy0, hyx1⟩ := Erdos556EvenH3H2.unpack_bipCycle (by omega) G hbip hcyc
  let AC : Finset (Fin a) := Finset.univ.image x
  let YC : Finset (Fin b) := Finset.univ.image y
  have hAC : AC.card = L := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  have hYC : YC.card = L := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_fin]
  refine ⟨AC, YC, hAC, hYC, ?_, ?_⟩
  · -- Part 1: Chord bound 5 * e(AC, YC) <= max (10 * L) (m^2 + 8m)
    have heC_eq :
        (Finset.univ.filter fun p : Fin a × Fin b =>
          p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        ∑ g : Fin L,
          (Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl (x i)) (Sum.inr (y (i + g)))).card := by
      have hpair :
          (Finset.univ.filter fun p : Fin a × Fin b =>
            p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
          (Finset.univ.filter fun q : Fin L × Fin L =>
            G.Adj (Sum.inl (x q.1)) (Sum.inr (y (q.1 + q.2)))).card := by
        symm
        refine Finset.card_bij (fun q _ => (x q.1, y (q.1 + q.2))) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨Finset.mem_image_of_mem x (Finset.mem_univ _),
            Finset.mem_image_of_mem y (Finset.mem_univ _), hq⟩
        · intro q₁ _ q₂ _ heq
          have h1 : q₁.1 = q₂.1 := hx (congrArg Prod.fst heq)
          have h2 : q₁.1 + q₁.2 = q₂.1 + q₂.2 := hy (congrArg Prod.snd heq)
          rw [h1] at h2
          exact Prod.ext h1 (add_left_cancel h2)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp.1
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp.2.1
          refine ⟨(i, j - i), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hadd : i + (j - i) = j := by abel
            rw [hadd, hi, hj]
            exact hp.2.2
          · have hadd : i + (j - i) = j := by abel
            rw [hadd]
            exact Prod.ext hi hj
      rw [hpair, Finset.card_filter, Fintype.sum_prod_type_right]
      congr 1
      ext g
      rw [Finset.card_filter]
    rw [heC_eq]
    let fC : Fin L → ℕ := fun g =>
      (Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl (x i)) (Sum.inr (y (i + g)))).card
    change 5 * ∑ g : Fin L, fC g ≤ max (10 * L) (m * m + 8 * m)
    by_cases hbig : m - 2 ≤ d
    · -- No chords at all for 1 <= g.val <= L - 2
      have hzero : ∀ g : Fin L, 1 ≤ g.val → g.val ≤ L - 2 → fC g = 0 := by
        intro g hg1 hg2
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hchord
        have hgap := Erdos556EvenH3H2.single_chord_gap hm (by omega) G hno x y hx hy hxy0 hyx1
          i g hg1 hg2 hchord
        omega
      have hsum_le : ∑ g : Fin L, fC g ≤ 2 * L := by
        have hle : ∀ g : Fin L, fC g ≤ if g.val = 0 ∨ g.val = L - 1 then L else 0 := by
          intro g
          split_ifs with h0
          · calc fC g ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
              _ = L := Fintype.card_fin L
          · have : fC g = 0 := hzero g (by omega) (by omega)
            omega
        calc ∑ g : Fin L, fC g
            ≤ ∑ g : Fin L, (if g.val = 0 ∨ g.val = L - 1 then L else 0) :=
              Finset.sum_le_sum (fun g _ => hle g)
          _ = L * (Finset.univ.filter fun g : Fin L => g.val = 0 ∨ g.val = L - 1).card := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
                Nat.mul_comm]
          _ ≤ L * 2 := by
              have hcard2 : (Finset.univ.filter fun g : Fin L => g.val = 0 ∨ g.val = L - 1).card ≤ 2 := by
                have hsub : (Finset.univ.filter fun g : Fin L => g.val = 0 ∨ g.val = L - 1) ⊆
                    ({⟨0, by omega⟩, ⟨L - 1, by omega⟩} : Finset (Fin L)) := by
                  intro g hg
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton] at hg ⊢
                  rcases hg with h | h
                  · left; exact Fin.ext h
                  · right; exact Fin.ext h
                calc _ ≤ ({⟨0, by omega⟩, ⟨L - 1, by omega⟩} : Finset (Fin L)).card :=
                      Finset.card_le_card hsub
                  _ ≤ 2 := Finset.card_le_two
              exact Nat.mul_le_mul_left L hcard2
          _ = 2 * L := Nat.mul_comm L 2
      exact le_max_of_le_left (by omega)
    · -- 8 <= d <= m - 3
      let r := (d + 3) / 2
      have hr_ge : 5 ≤ r := by omega
      have hr_le : r ≤ L := by omega
      have h2r : d + 2 ≤ 2 * r := by omega
      have hfg : ∀ g : Fin L,
          r * fC g ≤
            if g.val = 0 ∨ g.val = L - 1 then r * L
            else if d + 1 ≤ g.val ∧ g.val ≤ m - 2 then L
            else 0 := by
        intro g
        split_ifs with h0 hmid
        · have hle : fC g ≤ L := by
            calc fC g ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
              _ = L := Fintype.card_fin L
          exact Nat.mul_le_mul_left r hle
        · -- Apply window_double_count with w = r, c = 1
          let Sg := Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl (x i)) (Sum.inr (y (i + g)))
          have hwin : ∀ i : Fin L,
              (Finset.univ.filter fun j : Fin r => (i + Fin.castLE hr_le j) ∈ Sg).card ≤ 1 := by
            intro i
            rw [Finset.card_le_one]
            intro j₁ hj₁ j₂ hj₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sg] at hj₁ hj₂
            by_contra hne
            have hne' : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
            rcases lt_or_gt_of_ne hne' with hlt | hlt
            · have hk1 : 1 ≤ j₂.val - j₁.val := by omega
              have hk2 : 2 * (j₂.val - j₁.val) ≤ d + 1 := by omega
              have hstep : (i + ⟨j₁.val, by omega⟩ : Fin L) + ⟨j₂.val - j₁.val, by omega⟩ =
                  i + ⟨j₂.val, by omega⟩ := by
                rw [add_assoc]
                congr 1
                apply Fin.ext
                simp only [Fin.val_add]
                rw [Nat.mod_eq_of_lt (by omega : j₁.val + (j₂.val - j₁.val) < L)]
                omega
              exact Erdos556EvenH3H2.double_chord_forb hm (by omega) G hno x y hx hy hxy0 hyx1
                (i + ⟨j₁.val, by omega⟩) g hmid.1 hmid.2 (j₂.val - j₁.val) hk1 hk2
                hj₁ (by rw [hstep]; exact hj₂)
            · have hk1 : 1 ≤ j₁.val - j₂.val := by omega
              have hk2 : 2 * (j₁.val - j₂.val) ≤ d + 1 := by omega
              have hstep : (i + ⟨j₂.val, by omega⟩ : Fin L) + ⟨j₁.val - j₂.val, by omega⟩ =
                  i + ⟨j₁.val, by omega⟩ := by
                rw [add_assoc]
                congr 1
                apply Fin.ext
                simp only [Fin.val_add]
                rw [Nat.mod_eq_of_lt (by omega : j₂.val + (j₁.val - j₂.val) < L)]
                omega
              exact Erdos556EvenH3H2.double_chord_forb hm (by omega) G hno x y hx hy hxy0 hyx1
                (i + ⟨j₂.val, by omega⟩) g hmid.1 hmid.2 (j₁.val - j₂.val) hk1 hk2
                hj₂ (by rw [hstep]; exact hj₁)
          have hwc := Erdos556EvenH3H2.window_double_count r 1 hr_le Sg hwin
          simpa [fC, Sg] using hwc
        · have hzero : fC g = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hchord
            have hgap := Erdos556EvenH3H2.single_chord_gap hm (by omega) G hno x y hx hy hxy0 hyx1
              i g (by omega) (by omega) hchord
            exact hmid hgap
          simp [hzero]
      have hsum_r : r * ∑ g : Fin L, fC g ≤ 2 * r * L + (m - 2 - d) * L := by
        rw [Finset.mul_sum]
        have h1 : ∑ g : Fin L, r * fC g ≤
            ∑ g : Fin L,
              ((if g.val = 0 ∨ g.val = L - 1 then r * L else 0) +
               (if d + 1 ≤ g.val ∧ g.val ≤ m - 2 then L else 0)) := by
          refine Finset.sum_le_sum (fun g _ => ?_)
          have hg := hfg g
          split_ifs at hg ⊢ <;> omega
        rw [Finset.sum_add_distrib] at h1
        have hs1 : (∑ g : Fin L, if g.val = 0 ∨ g.val = L - 1 then r * L else 0) ≤ 2 * r * L := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          have hcard2 : (Finset.univ.filter fun g : Fin L => g.val = 0 ∨ g.val = L - 1).card ≤ 2 := by
            have hsub : (Finset.univ.filter fun g : Fin L => g.val = 0 ∨ g.val = L - 1) ⊆
                ({⟨0, by omega⟩, ⟨L - 1, by omega⟩} : Finset (Fin L)) := by
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton] at hg ⊢
              rcases hg with h | h
              · left; exact Fin.ext h
              · right; exact Fin.ext h
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          exact (Nat.mul_le_mul_right (r * L) hcard2).trans_eq (by ring)
        have hs2 : (∑ g : Fin L, if d + 1 ≤ g.val ∧ g.val ≤ m - 2 then L else 0) ≤
            (m - 2 - d) * L := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          have hcardm : (Finset.univ.filter fun g : Fin L => d + 1 ≤ g.val ∧ g.val ≤ m - 2).card ≤
              m - 2 - d := by
            have hsub : (Finset.univ.filter fun g : Fin L => d + 1 ≤ g.val ∧ g.val ≤ m - 2) ⊆
                (Finset.Icc (d + 1) (m - 2)).attach.image
                  (fun k => (⟨k.1, by have hk := (Finset.mem_Icc.mp k.2).2; omega⟩ : Fin L)) := by
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hg ⊢
              exact ⟨⟨g.val, Finset.mem_Icc.mpr hg⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
            calc _ ≤ ((Finset.Icc (d + 1) (m - 2)).attach.image _).card := Finset.card_le_card hsub
              _ ≤ (Finset.Icc (d + 1) (m - 2)).attach.card := Finset.card_image_le
              _ = (Finset.Icc (d + 1) (m - 2)).card := Finset.card_attach
              _ = m - 2 - d := by rw [Nat.card_Icc]; omega
          exact Nat.mul_le_mul_right L hcardm
        omega
      have hfinal : 5 * ∑ g : Fin L, fC g ≤ m * m + 8 * m := by
        set Ssum := ∑ g : Fin L, fC g
        have h2m : 2 ≤ m := by omega
        have hdm2 : d ≤ m - 2 := by omega
        dsimp only [L] at hsum_r
        have hmul2 : (d + 2) * Ssum ≤ 2 * m * (m + d) := by
          by_cases hle2 : Ssum ≤ 2 * (m + d)
          · calc (d + 2) * Ssum ≤ (d + 2) * (2 * (m + d)) := Nat.mul_le_mul_left _ hle2
              _ = 2 * (d + 2) * (m + d) := by ring
              _ ≤ 2 * m * (m + d) := Nat.mul_le_mul_right _ (by omega)
          · have hgt2 : 2 * (m + d) ≤ Ssum := by omega
            have h1 : (d + 2) * (Ssum - 2 * (m + d)) ≤ (2 * r) * (Ssum - 2 * (m + d)) :=
              Nat.mul_le_mul_right _ h2r
            have h2 : (2 * r) * (Ssum - 2 * (m + d)) ≤ 2 * ((m - 2 - d) * (m + d)) := by
              zify [hgt2] at hsum_r ⊢; nlinarith
            have h3 := h1.trans h2
            zify [hgt2, h2m, hdm2] at h3 ⊢; nlinarith
        have hstep : 5 * (2 * m * (m + d)) ≤ (d + 2) * (m * m + 8 * m) := by
          zify at hm hd ⊢
          have hd8 : (0 : ℤ) ≤ ↑d - 8 := by omega
          have hm2 : (0 : ℤ) ≤ ↑m * ↑m - 2 * ↑m := by nlinarith
          nlinarith [mul_nonneg hd8 hm2]
        nlinarith
      exact le_max_of_le_right hfinal
  · -- Part 2: External degree bound 11 * e(cross) <= ((a - L) + (b - L)) * (2 * m + 16)
    let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
      p.1 ∉ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
    let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ AC ∧ p.2 ∉ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
    have hcard_cross :
        (Finset.univ.filter fun p : Fin a × Fin b =>
          ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card = E1.card + E2.card := by
      have hdisj : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hp1.1 hp2.1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext p
      simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hcard_cross, Nat.mul_add, Nat.add_mul]
    have hE1 : 11 * E1.card ≤ (a - L) * (2 * m + 16) := by
      have hE1_sum : E1.card = ∑ u ∈ ACᶜ,
          (Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl u) (Sum.inr (y i))).card := by
        have h1 : E1.card = ∑ u ∈ ACᶜ,
            (Finset.univ.filter fun v : Fin b => v ∈ YC ∧ G.Adj (Sum.inl u) (Sum.inr v)).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          rw [← Finset.sum_subset (Finset.subset_univ ACᶜ)]
          · refine Finset.sum_congr rfl (fun u hu => ?_)
            have hu' : u ∉ AC := Finset.mem_compl.mp hu
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            simp [hu']
          · intro u _ hu
            have hu' : u ∈ AC := by simpa using hu
            simp [hu']
        rw [h1]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        symm
        refine Finset.card_bij (fun i _ => y i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨Finset.mem_image_of_mem y (Finset.mem_univ i), hi⟩
        · intro i₁ _ i₂ _ h
          exact hy h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv.1
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv.2⟩, rfl⟩
      rw [hE1_sum, Finset.mul_sum]
      calc ∑ u ∈ ACᶜ, 11 * (Finset.univ.filter fun i : Fin L =>
              G.Adj (Sum.inl u) (Sum.inr (y i))).card
          ≤ ∑ _u ∈ ACᶜ, (2 * m + 16) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have hu' : ∀ j : Fin L, x j ≠ u := by
              intro j hj
              exact Finset.mem_compl.mp hu (hj ▸ Finset.mem_image_of_mem x (Finset.mem_univ j))
            exact Erdos556EvenH3H2.ext_deg_left hm hd G hno x y hx hy hxy0 hyx1 u hu'
        _ = (a - L) * (2 * m + 16) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin, hAC]
    have hE2 : 11 * E2.card ≤ (b - L) * (2 * m + 16) := by
      have hE2_sum : E2.card = ∑ v ∈ YCᶜ,
          (Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl (x i)) (Sum.inr v)).card := by
        have h1 : E2.card = ∑ v ∈ YCᶜ,
            (Finset.univ.filter fun u : Fin a => u ∈ AC ∧ G.Adj (Sum.inl u) (Sum.inr v)).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          rw [← Finset.sum_subset (Finset.subset_univ YCᶜ)]
          · refine Finset.sum_congr rfl (fun v hv => ?_)
            have hv' : v ∉ YC := Finset.mem_compl.mp hv
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            simp [hv']
          · intro v _ hv
            have hv' : v ∈ YC := by simpa using hv
            simp [hv']
        rw [h1]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        symm
        refine Finset.card_bij (fun i _ => x i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩
        · intro i₁ _ i₂ _ h
          exact hx h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu.1
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu.2⟩, rfl⟩
      rw [hE2_sum, Finset.mul_sum]
      calc ∑ v ∈ YCᶜ, 11 * (Finset.univ.filter fun i : Fin L =>
              G.Adj (Sum.inl (x i)) (Sum.inr v)).card
          ≤ ∑ _v ∈ YCᶜ, (2 * m + 16) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hv' : ∀ j : Fin L, y j ≠ v := by
              intro j hj
              exact Finset.mem_compl.mp hv (hj ▸ Finset.mem_image_of_mem y (Finset.mem_univ j))
            exact Erdos556EvenH3H2.ext_deg_right hm hd G hno x y hx hy hxy0 hyx1 v hv'
        _ = (b - L) * (2 * m + 16) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin, hYC]
    dsimp only [L] at hE1 hE2
    omega

end
