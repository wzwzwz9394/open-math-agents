import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! The marked polygon estimate from a bounded partition and side coverage. -/

open private evalG relDist Geod Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private LongPolygon nextVertex from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (relDist_symm relDist_triangle)

open scoped BigOperators

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1

private structure Polygon {G : Type} (d : G → G → ℕ) where
  n : ℕ
  v : Fin n → G
  color : Fin n → Fin 3
  path : (i : Fin n) → Fin (d (v i) (v (nextVertex i)) + 1) → G
  geod : ∀ i, Geod d (v i) (v (nextVertex i)) (path i)

variable {G : Type} {d : G → G → ℕ}

private abbrev Polygon.len (P : Polygon d) (i : Fin P.n) : ℕ := d (P.v i) (P.v (nextVertex i))

private def Polygon.total (P : Polygon d) (c : Fin 3) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => P.color i = c), P.len i

private structure SideEmbedding (P Q : Polygon d) (i : Fin Q.n) where
  origin : Fin P.n
  color_eq : P.color origin = Q.color i
  offset : ℕ
  fits : offset + Q.len i ≤ P.len origin
  path_eq : ∀ k : Fin (Q.len i + 1),
    Q.path i k = P.path origin ⟨offset + k.val, by
      change offset + k.val < P.len origin + 1
      have hk := k.isLt
      omega⟩

private structure Piece (P : Polygon d) where
  poly : Polygon d
  min_sides : 2 ≤ poly.n
  max_sides : poly.n ≤ 19
  embed : ∀ i : Fin poly.n, poly.color i ≠ 2 → SideEmbedding P poly i
  distinct : ∀ i j hi hj, (embed i hi).origin = (embed j hj).origin → i = j

private def Overlap (P : Polygon d) (R a : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ P.color i = 0 ∧ P.color j ≠ 2 ∧
    ∃ (i₀ i₁ : Fin (P.len i + 1)) (j₀ j₁ : Fin (P.len j + 1)),
      i₀.val ≤ i₁.val ∧ j₀.val ≤ j₁.val ∧
      a ≤ 4000 * (i₁.val - i₀.val) ∧ a ≤ 4000 * (j₁.val - j₀.val) ∧
      ((d (P.path i i₀) (P.path j j₀) ≤ R ∧ d (P.path i i₁) (P.path j j₁) ≤ R) ∨
       (d (P.path i i₀) (P.path j j₁) ≤ R ∧ d (P.path i i₁) (P.path j j₀) ≤ R))

private theorem lift_overlap {P : Polygon d} (Q : Piece P) {R a : ℕ}
    (h : Overlap Q.poly R a) : Overlap P R a := by
  obtain ⟨i, j, hij, hi, hj, i₀, i₁, j₀, j₁, hii, hjj, hli, hlj, hd⟩ := h
  have hi' : Q.poly.color i ≠ 2 := by simp [hi]
  let I := Q.embed i hi'
  let J := Q.embed j hj
  let f (k : Fin (Q.poly.len i + 1)) : Fin (P.len I.origin + 1) :=
    ⟨I.offset + k.val, by have := I.fits; omega⟩
  let g (k : Fin (Q.poly.len j + 1)) : Fin (P.len J.origin + 1) :=
    ⟨J.offset + k.val, by have := J.fits; omega⟩
  refine ⟨I.origin, J.origin, fun he => hij (Q.distinct i j hi' hj he),
    I.color_eq.trans hi, J.color_eq ▸ hj, f i₀, f i₁, g j₀, g j₁, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [f] using hii
  · simpa [g] using hjj
  · simpa [f, Nat.add_sub_add_left] using hli
  · simpa [g, Nat.add_sub_add_left] using hlj
  · rw [← I.path_eq i₀, ← I.path_eq i₁, ← J.path_eq j₀, ← J.path_eq j₁]
    exact hd

private theorem choose_side {P : Polygon d} {n a K : ℕ} (Q : Fin n → Piece P)
    (hcount : (∑ k, (Q k).poly.n) ≤ 5 * P.n)
    (hmarked : (∑ k, (Q k).poly.total 0) = P.total 0)
    (hbad : (∑ k, (Q k).poly.total 2) ≤ P.total 2 + K * P.n)
    (ha : 100 * K ≤ a) (h0 : a * P.n < P.total 0)
    (h2 : 4000 * P.total 2 < a * P.n) :
    ∃ (k : Fin n) (i : Fin (Q k).poly.n),
      (Q k).poly.color i = 0 ∧ a < 20 * (Q k).poly.len i ∧
        2 * (Q k).poly.total 2 < (Q k).poly.len i := by
  classical
  by_contra! h
  have hlocal (k : Fin n) :
      20 * (Q k).poly.total 0 ≤ a * (Q k).poly.n + 760 * (Q k).poly.total 2 := by
    let S := (Q k).poly
    have hp (i : Fin S.n) (hi : i ∈ Finset.univ.filter (fun i => S.color i = 0)) :
        20 * S.len i ≤ a + 40 * S.total 2 := by
      have hi' := (Finset.mem_filter.mp hi).2
      by_cases hlarge : a < 20 * S.len i
      · have hsmall : S.len i ≤ 2 * S.total 2 := h k i hi' hlarge
        omega
      · omega
    calc
      20 * S.total 0 ≤ (Finset.univ.filter (fun i => S.color i = 0)).card *
          (a + 40 * S.total 2) := by
        rw [Polygon.total, Finset.mul_sum]
        exact Finset.sum_le_card_nsmul _ _ _ hp
      _ ≤ S.n * (a + 40 * S.total 2) := by
        apply Nat.mul_le_mul_right
        simpa using Finset.card_filter_le (s := Finset.univ) (fun i => S.color i = 0)
      _ ≤ a * S.n + 760 * S.total 2 := by
        rw [Nat.mul_add, Nat.mul_comm S.n a, ← Nat.mul_assoc]
        have hn : S.n ≤ 19 := (Q k).max_sides
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun k _ => hlocal k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hmarked] at hsum
  have hn := Nat.mul_le_mul_left a hcount
  have hb := Nat.mul_le_mul_left 760 hbad
  have hk := Nat.mul_le_mul_right P.n ha
  rw [Nat.mul_assoc] at hk
  rw [show a * (5 * P.n) = 5 * (a * P.n) by ring] at hn
  rw [Nat.mul_add] at hb
  omega

private theorem geod_sub {P : Polygon d} (i : Fin P.n)
    (s t : Fin (P.len i + 1)) (h : s ≤ t) :
    d (P.path i s) (P.path i t) = t.val - s.val := by
  rw [(P.geod i).2.2]
  have h' : (s.val : ℤ) ≤ (t.val : ℤ) := by exact_mod_cast (show s.val ≤ t.val from h)
  omega

private theorem fiber_bound {A G : Type} [Group G] (X : A → G)
    (hs : Function.Surjective (evalG X)) (P : Polygon (relDist X))
    (R a : ℕ) (i : Fin P.n) (hi : P.color i = 0)
    (cover : ∀ k : Fin (P.len i + 1),
      ∃ (j : Fin P.n) (l : Fin (P.len j + 1)),
        i ≠ j ∧ relDist X (P.path i k) (P.path j l) ≤ R)
    (noOverlap : ¬ Overlap P R a) :
    P.len i + 1 ≤ P.n * (a / 4000 + 2 * R + 1) + P.total 2 := by
  classical
  choose j l hne hclose using cover
  let fiber (t : Fin P.n) := Finset.univ.filter (fun k => j k = t)
  let b := a / 4000 + 2 * R + 1
  have count (t : Fin P.n) :
      (fiber t).card ≤ b + if P.color t = 2 then P.len t else 0 := by
    by_cases hf : (fiber t).Nonempty
    · let u := (fiber t).min' hf
      let v := (fiber t).max' hf
      have huv : u ≤ v := Finset.min'_le_max' (fiber t) hf
      have hu : j u = t := (Finset.mem_filter.mp (show u ∈ fiber t from
        Finset.min'_mem (fiber t) hf)).2
      have hv : j v = t := (Finset.mem_filter.mp (show v ∈ fiber t from
        Finset.max'_mem (fiber t) hf)).2
      have close_for (k : Fin (P.len i + 1)) (r : Fin P.n) (hr : j k = r) :
          ∃ k' : Fin (P.len r + 1), relDist X (P.path i k) (P.path r k') ≤ R := by
        subst r
        exact ⟨l k, hclose k⟩
      obtain ⟨u', hU⟩ := close_for u t hu
      obtain ⟨v', hV⟩ := close_for v t hv
      have hcard : (fiber t).card ≤ v.val - u.val + 1 := by
        have hf' : (fiber t).card ≤ (Finset.Icc u.val v.val).card := by
          refine Finset.card_le_card_of_injOn (fun k => k.val) ?_ (fun _ _ _ _ he => Fin.ext he)
          intro k hk
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
        rw [Nat.card_Icc] at hf'
        have hval : u.val ≤ v.val := huv
        omega
      have hdist (w z : G) (hw : relDist X (P.path i u) w ≤ R)
          (hz : relDist X (P.path i v) z ≤ R) :
          v.val - u.val ≤ relDist X w z + 2 * R ∧
          relDist X w z ≤ v.val - u.val + 2 * R := by
        have h₁ := relDist_triangle X hs (P.path i u) w (P.path i v)
        have h₂ := relDist_triangle X hs w z (P.path i v)
        have h₃ := relDist_triangle X hs w (P.path i u) z
        have h₄ := relDist_triangle X hs (P.path i u) (P.path i v) z
        rw [geod_sub i u v huv] at h₁ h₄
        rw [relDist_symm X hs z (P.path i v)] at h₂
        rw [relDist_symm X hs w (P.path i u)] at h₃
        omega
      have short {s t' : Fin (P.len t + 1)} (hst : s ≤ t')
          (hgap : v.val - u.val ≤ t'.val - s.val + 2 * R)
          (hgap' : t'.val - s.val ≤ v.val - u.val + 2 * R)
          (hends :
            (relDist X (P.path i u) (P.path t s) ≤ R ∧
             relDist X (P.path i v) (P.path t t') ≤ R) ∨
            (relDist X (P.path i u) (P.path t t') ≤ R ∧
             relDist X (P.path i v) (P.path t s) ≤ R)) :
          (fiber t).card ≤ b + if P.color t = 2 then P.len t else 0 := by
        have hl : t'.val ≤ P.len t := by have := t'.isLt; omega
        by_cases ht : P.color t = 2
        · rw [if_pos ht]
          dsimp [b]
          omega
        · rw [if_neg ht, add_zero]
          by_contra hh
          have h₁ : a ≤ 4000 * (v.val - u.val) := by dsimp [b] at hh; omega
          have h₂ : a ≤ 4000 * (t'.val - s.val) := by dsimp [b] at hh; omega
          exact noOverlap ⟨i, t, hu ▸ hne u, hi, ht, u, v, s, t', huv, hst, h₁, h₂, hends⟩
      have hd := hdist _ _ hU hV
      rcases le_total u' v' with h | h
      · rw [geod_sub t u' v' h] at hd
        exact short h hd.1 hd.2 (Or.inl ⟨hU, hV⟩)
      · rw [relDist_symm X hs (P.path t u') (P.path t v'), geod_sub t v' u' h] at hd
        exact short h hd.1 hd.2 (Or.inr ⟨hU, hV⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty]
      exact Nat.zero_le _
  have hcount := Finset.card_eq_sum_card_fiberwise
    (f := j) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change (Finset.univ : Finset (Fin (P.len i + 1))).card =
    ∑ t, (fiber t).card at hcount
  rw [Finset.card_univ, Fintype.card_fin] at hcount
  calc
    P.len i + 1 = ∑ t, (fiber t).card := hcount
    _ ≤ ∑ t, (b + if P.color t = 2 then P.len t else 0) :=
      Finset.sum_le_sum fun t _ => count t
    _ = P.n * b + P.total 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Polygon.total]
      simp

/-- Balanced cuts split a polygon into bounded polygons with linear total cost.
New sides have color two, and all other sides retain their original indices. -/
def H1 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) → Thin X →
    ∃ K : ℕ, ∀ P : Polygon (relDist X), ∃ (n : ℕ) (piece : Fin n → Piece P),
      (∑ k, (piece k).poly.n) ≤ 5 * P.n ∧
      (∑ k, (piece k).poly.total 0) = P.total 0 ∧
      (∑ k, (piece k).poly.total 2) ≤ P.total 2 + K * P.n

/-- Each vertex on a side of a bounded polygon lies near a different side. -/
def H2 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) → Thin X →
    ∃ R : ℕ, ∀ (P : Polygon (relDist X)), 2 ≤ P.n → P.n ≤ 19 →
      ∀ (i : Fin P.n) (k : Fin (P.len i + 1)),
        ∃ (j : Fin P.n) (l : Fin (P.len j + 1)),
          i ≠ j ∧ relDist X (P.path i k) (P.path j l) ≤ R

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 →
    OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro h₁ h₂ A G inst X hs ht
  obtain ⟨K, hK⟩ := h₁ A G X hs ht
  obtain ⟨R, hR⟩ := h₂ A G X hs ht
  refine ⟨R, 100 * K + 2000 * (2 * R + 1) + 1, by omega, ?_⟩
  intro m v color q hq a ha
  let P : Polygon (relDist X) := ⟨m, v, color, q, hq⟩
  change a * P.n < P.total 0 → 4000 * P.total 2 < a * P.n → Overlap P R a
  intro h0 h2
  obtain ⟨n, Q, hn, hm, hb⟩ := hK P
  obtain ⟨k, i, hi, hl, hbad⟩ := choose_side Q hn hm hb (by omega) h0 h2
  apply lift_overlap (Q k)
  by_contra noOverlap
  let S := (Q k).poly
  let b := a / 4000 + 2 * R + 1
  have hc : S.len i + 1 ≤ S.n * b + S.total 2 :=
    fiber_bound X hs S R a i hi (hR S (Q k).min_sides (Q k).max_sides i) noOverlap
  have hn' : S.n * b ≤ 19 * b := Nat.mul_le_mul_right b (Q k).max_sides
  change a < 20 * S.len i at hl
  change 2 * S.total 2 < S.len i at hbad
  dsimp [b] at hc hn'
  omega

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
